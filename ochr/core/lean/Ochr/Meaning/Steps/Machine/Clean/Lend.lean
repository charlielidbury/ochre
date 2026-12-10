import Ochr.Meaning.Steps.Machine.Clean.Gen

/-!
# The leaf `lendV`/`lendT` keeps a value clean (mc3, 2026-12-05; the brief's step 1)

`lendV` (and `lendT` through a term) changes only loans, marks and borrows' labels, at the positions it walks: a
borrow's content, a mark's content, a successor, a closure's or Π-type's captures and code (not its recorded types), a
sealed program's text, a constructor value's FIELDS (not its parameters). It never walks a `&`-sensitive position (a
borrow type, an inductive type's or a constructor value's parameters, `Eq`) nor a recorded type, and it reads and writes
no state. So every atom test that is false at the atoms it builds and reads only what it keeps (`LendStable`) stays false:
the four halves of "clean" are such tests.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-! ## The atom walks over lists -/

theorem anyAtomList_false_iff {P : Value → Bool} :
    ∀ {l : List Value}, Value.anyAtomList P l = false ↔ ∀ a ∈ l, a.anyAtom P = false
  | [] => by simp [Value.anyAtomList]
  | a :: as => by simp [Value.anyAtomList, anyAtomList_false_iff (l := as)]

theorem Term.anyAtomList_false_iff {P : Value → Bool} :
    ∀ {l : List Term}, Term.anyAtomList P l = false ↔ ∀ a ∈ l, a.anyAtom P = false
  | [] => by simp [Term.anyAtomList]
  | a :: as => by simp [Term.anyAtomList, Term.anyAtomList_false_iff (l := as)]

theorem Term.anyAtomArms_false_iff {P : Value → Bool} :
    ∀ {l : List (Hint × Term)}, Term.anyAtomArms P l = false ↔ ∀ a ∈ l, a.2.anyAtom P = false
  | [] => by simp [Term.anyAtomArms]
  | a :: as => by simp [Term.anyAtomArms, Term.anyAtomArms_false_iff (l := as)]

/-! ## `mapM` with a per-element postcondition read at no state -/

variable {A : MState}

/-- **A `mapM` over a list**: each element meeting `R` is mapped to one meeting `S` (at every anchor), so every result
meets `S`. -/
theorem cleanInA_mapM_all {γ δ : Type} {f : γ → M δ} {R : γ → Prop} {S : δ → Prop}
    (hf : ∀ a B, R a → CleanInA B (f a) (fun b _ => S b)) :
    ∀ (xs : List γ) (B : MState), (∀ a ∈ xs, R a) → CleanInA B (xs.mapM f) (fun bs _ => ∀ b ∈ bs, S b)
  | [], _, _ => cleanInA_pure _ fun _ _ => by simp
  | a :: as, B, h => by
    rw [List.mapM_cons]
    refine cleanInA_bind (hf a B (h a (List.mem_cons_self ..))) fun b s₁ _ hb => ?_
    refine cleanInA_bind (cleanInA_mapM_all hf as s₁ fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs s₂ _ hbs => ?_
    exact cleanInA_pure _ fun _ _ => by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hb
      · exact hbs y hy

end Ochr.Meaning.Steps.Form.Master

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

theorem CleanInA.post' {A : MState} {α : Type} {x : M α} {P Q : α → MState → Prop} (h : CleanInA A x P)
    (hPQ : ∀ a s, P a s → Q a s) : CleanInA A x Q := fun s f l a s' f' l' hs e =>
  let ⟨h1, h2⟩ := h s f l a s' f' l' hs e; ⟨h1, hPQ a s' h2⟩

/-! ## The atom tests `lendV` cannot make true -/

/-- An atom test false at every atom `lendV` builds (a loan, a mark, a borrow, a successor), and reading of a closure, a
Π-type, a sealed program and a constructor value only what `lendV` keeps (the recorded types, the parameters). -/
structure LendStable (P : Value → Bool) : Prop where
  loan : ∀ m, P (.loan m) = false
  gloan : ∀ m w, P (.gloan m w) = false
  borrow : ∀ m w, P (.borrow m w) = false
  succ : ∀ w, P (.succ w) = false
  clo : ∀ cs t rd cs' t', P (.clo cs' t' rd) = P (.clo cs t rd)
  tPi : ∀ cs t rd cs' t', P (.tPi cs' t' rd) = P (.tPi cs t rd)
  sealed : ∀ t t', P (.sealed t') = P (.sealed t)
  ind : ∀ ty c h ps fs fs', P (.ind ty c h ps fs') = P (.ind ty c h ps fs)

/-- The fact at fuel `n`, both functions. -/
def LendAt (P : Value → Bool) (n : Nat) : Prop :=
  (∀ op v B, v.anyAtom P = false → CleanInA B (lendV n op v) (fun r _ => r.anyAtom P = false)) ∧
  (∀ op t B, t.anyAtom P = false → CleanInA B (lendT n op t) (fun r _ => r.anyAtom P = false))

theorem lentTo_anyAtom {P : Value → Bool} (hP : LendStable P) {w : Value} (hw : w.anyAtom P = false) :
    ∀ to : List Nat, (lentTo to w).anyAtom P = false
  | [] => hw
  | m :: ms => by
    simp only [lentTo, List.foldr_cons] at *
    have ih := lentTo_anyAtom hP hw ms
    simp only [lentTo] at ih
    split
    · exact ih
    · simp [Value.anyAtom, hP.gloan, ih]

theorem lendAt (P : Value → Bool) (hP : LendStable P) : ∀ n, LendAt P n := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by unfold Ochr.lendV; exact cleanInA_exhausted _,
      fun _ _ _ _ => by unfold Ochr.lendT; exact cleanInA_exhausted _⟩
  | succ n ih =>
    refine ⟨fun op v B hv => ?_, fun op t B ht => ?_⟩
    · have hpure : ∀ {B : MState} (w : Value), w.anyAtom P = false →
          CleanInA B (pure w : M Value) (fun r _ => r.anyAtom P = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hL : ∀ (cs : List Value) B, Value.anyAtomList P cs = false →
          CleanInA B (cs.mapM (lendV n op)) (fun r _ => Value.anyAtomList P r = false) := fun cs B h =>
        (cleanInA_mapM_all (fun a B ha => hV op a B ha) cs B (anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => anyAtomList_false_iff.2 hr
      unfold Ochr.lendV
      rcases op with ⟨l, g⟩ | ⟨l, to⟩ | ⟨l, g⟩ <;> simp only <;> split
      all_goals first | exact hpure v hv | skip
      all_goals (cases v <;> simp only)
      all_goals first | exact hpure _ hv | skip
      all_goals simp only [Value.anyAtom, Bool.or_eq_false_iff] at hv
      -- one sub-value, rebuilt under a loan-free constructor (a mark's `if` split first)
      all_goals (try split) <;> first
        | (apply hpure; simp [Value.anyAtom, hP.gloan, hP.loan, hv.2]; done)
        | (refine cleanInA_bind (hV _ _ _ hv.2) fun w' _ _ hw' => ?_
           (try split) <;> (apply hpure; (try split) <;>
             simp [Value.anyAtom, hP.succ, hP.borrow, hP.gloan, hw', lentTo_anyAtom hP hw']); done)
        | (refine cleanInA_bind (hT _ _ _ hv.2) fun t' _ _ ht' => ?_
           apply hpure; simp only [Value.anyAtom, (hP.sealed _ t').trans hv.1, ht', Bool.or_false]; done)
        | (refine cleanInA_bind (hL _ _ hv.2.1.1) fun cs' _ _ hcs' => cleanInA_bind (hT _ _ _ hv.2.1.2) fun t' _ _ ht' => ?_
           apply hpure
           first
             | simp only [Value.anyAtom, (hP.clo _ _ _ cs' t').trans hv.1, hcs', ht', hv.2.2, Bool.or_false]
             | simp only [Value.anyAtom, (hP.tPi _ _ _ cs' t').trans hv.1, hcs', ht', hv.2.2, Bool.or_false]
           done)
        | (refine cleanInA_bind (hL _ _ hv.2.2) fun fs' _ _ hfs' => ?_
           apply hpure; simp only [Value.anyAtom, (hP.ind _ _ _ _ _ fs').trans hv.1, hv.2.1, hfs', Bool.or_false]; done)
    · have hpure : ∀ {B : MState} (w : Term), w.anyAtom P = false →
          CleanInA B (pure w : M Term) (fun r _ => r.anyAtom P = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hLT : ∀ (ts : List Term) B, Term.anyAtomList P ts = false →
          CleanInA B (ts.mapM (lendT n op)) (fun r _ => Term.anyAtomList P r = false) := fun ts B h =>
        (cleanInA_mapM_all (fun a B ha => hT op a B ha) ts B (Term.anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => Term.anyAtomList_false_iff.2 hr
      have hA : ∀ (as : List (Hint × Term)) B, Term.anyAtomArms P as = false →
          CleanInA B (as.mapM fun (x : Hint × Term) => do pure (x.1, ← lendT n op x.2))
            (fun r _ => Term.anyAtomArms P r = false) := fun as B h =>
        (cleanInA_mapM_all (R := fun x : Hint × Term => x.2.anyAtom P = false)
          (S := fun x : Hint × Term => x.2.anyAtom P = false)
          (fun a B ha => cleanInA_bind (hT op a.2 B ha) fun r _ _ hr => cleanInA_pure _ fun _ _ => hr)
          as B (Term.anyAtomArms_false_iff.1 h)).post' fun _ _ hr => Term.anyAtomArms_false_iff.2 hr
      unfold Ochr.lendT
      cases t <;> simp only <;> simp only [Term.anyAtom, Bool.or_eq_false_iff] at ht
      all_goals first | (apply hpure; simp_all [Term.anyAtom]; done) | skip
      all_goals (repeat (first
        | refine cleanInA_bind (hV _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hT _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hLT _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hA _ _ (by simp_all)) fun _ _ _ _ => ?_))
      all_goals (apply hpure; simp_all [Term.anyAtom])

/-- **Lending creates no loan or mark where none was** (mc5, F8: the clause "a closure holds no loan" is kept by lending,
which rewrites captures): `lendV`/`lendT` of a loan-free value or term is loan-free (a loan or mark in the result comes
from one in the argument: a mark is put over a loan, a hole renamed, a mark's fill re-marked). -/
theorem lendAt_loan : ∀ n, LendAt loanAtom n := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by unfold Ochr.lendV; exact cleanInA_exhausted _,
      fun _ _ _ _ => by unfold Ochr.lendT; exact cleanInA_exhausted _⟩
  | succ n ih =>
    refine ⟨fun op v B hv => ?_, fun op t B ht => ?_⟩
    · have hpure : ∀ {B : MState} (w : Value), w.anyAtom loanAtom = false →
          CleanInA B (pure w : M Value) (fun r _ => r.anyAtom loanAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hL : ∀ (cs : List Value) B, Value.anyAtomList loanAtom cs = false →
          CleanInA B (cs.mapM (lendV n op)) (fun r _ => Value.anyAtomList loanAtom r = false) := fun cs B h =>
        (cleanInA_mapM_all (fun a B ha => hV op a B ha) cs B (anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => anyAtomList_false_iff.2 hr
      unfold Ochr.lendV
      rcases op with ⟨l, g⟩ | ⟨l, to⟩ | ⟨l, g⟩ <;> simp only <;> split
      all_goals first | exact hpure v hv | skip
      all_goals (cases v <;> simp only)
      all_goals first | exact hpure _ hv | skip
      all_goals simp only [Value.anyAtom, loanAtom, Bool.or_eq_false_iff] at hv
      all_goals (try (simp at hv; done))
      -- one sub-value, rebuilt under a loan-free constructor (a mark's `if` split first)
      all_goals (try split) <;> first
        | (apply hpure; simp [Value.anyAtom, loanAtom, hv.2]; done)
        | (refine cleanInA_bind (hV _ _ _ hv.2) fun w' _ _ hw' => ?_
           (try split) <;> (apply hpure; (try split) <;>
             simp [Value.anyAtom, loanAtom, hw']); done)
        | (refine cleanInA_bind (hT _ _ _ hv.2) fun t' _ _ ht' => ?_
           apply hpure; simp only [Value.anyAtom, loanAtom, ht', Bool.or_false]; done)
        | (refine cleanInA_bind (hL _ _ hv.2.1.1) fun cs' _ _ hcs' => cleanInA_bind (hT _ _ _ hv.2.1.2) fun t' _ _ ht' => ?_
           apply hpure
           first
             | simp only [Value.anyAtom, loanAtom, hcs', ht', hv.2.2, Bool.or_false]
             | simp only [Value.anyAtom, loanAtom, hcs', ht', hv.2.2, Bool.or_false]
           done)
        | (refine cleanInA_bind (hL _ _ hv.2.2) fun fs' _ _ hfs' => ?_
           apply hpure; simp only [Value.anyAtom, loanAtom, hv.2.1, hfs', Bool.or_false]; done)
    · have hpure : ∀ {B : MState} (w : Term), w.anyAtom loanAtom = false →
          CleanInA B (pure w : M Term) (fun r _ => r.anyAtom loanAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hLT : ∀ (ts : List Term) B, Term.anyAtomList loanAtom ts = false →
          CleanInA B (ts.mapM (lendT n op)) (fun r _ => Term.anyAtomList loanAtom r = false) := fun ts B h =>
        (cleanInA_mapM_all (fun a B ha => hT op a B ha) ts B (Term.anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => Term.anyAtomList_false_iff.2 hr
      have hA : ∀ (as : List (Hint × Term)) B, Term.anyAtomArms loanAtom as = false →
          CleanInA B (as.mapM fun (x : Hint × Term) => do pure (x.1, ← lendT n op x.2))
            (fun r _ => Term.anyAtomArms loanAtom r = false) := fun as B h =>
        (cleanInA_mapM_all (R := fun x : Hint × Term => x.2.anyAtom loanAtom = false)
          (S := fun x : Hint × Term => x.2.anyAtom loanAtom = false)
          (fun a B ha => cleanInA_bind (hT op a.2 B ha) fun r _ _ hr => cleanInA_pure _ fun _ _ => hr)
          as B (Term.anyAtomArms_false_iff.1 h)).post' fun _ _ hr => Term.anyAtomArms_false_iff.2 hr
      unfold Ochr.lendT
      cases t <;> simp only <;> simp only [Term.anyAtom, Bool.or_eq_false_iff] at ht
      all_goals first | (apply hpure; simp_all [Term.anyAtom]; done) | skip
      all_goals (repeat (first
        | refine cleanInA_bind (hV _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hT _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hLT _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hA _ _ (by simp_all)) fun _ _ _ _ => ?_))
      all_goals (apply hpure; simp_all [Term.anyAtom])

/-- Two facts about one run are one fact about it (the monad is deterministic). -/
theorem cleanInA_and' {A : MState} {α : Type} {x : M α} {P Q : α → MState → Prop} (h1 : CleanInA A x P)
    (h2 : CleanInA A x Q) : CleanInA A x (fun r s => P r s ∧ Q r s) := fun s f l r s' f' l' hs e =>
  ⟨(h1 s f l r s' f' l' hs e).1, (h1 s f l r s' f' l' hs e).2, (h2 s f l r s' f' l' hs e).2⟩

/-- `lentTo` puts marks only: a test false at a mark stays false. -/
theorem lentTo_anyAtom' {P : Value → Bool} (hg : ∀ m w, P (.gloan m w) = false) {w : Value} (hw : w.anyAtom P = false) :
    ∀ to : List Nat, (lentTo to w).anyAtom P = false
  | [] => hw
  | m :: ms => by
    simp only [lentTo, List.foldr_cons] at *
    have ih := lentTo_anyAtom' hg hw ms
    simp only [lentTo] at ih
    split
    · exact ih
    · simp [Value.anyAtom, hg, ih]

/-- **Lending creates no borrow where none was** (mc13, design (α): a lend keeps a value's no-borrow clauses, `lendV`'s
rebuilds relabel a borrow in place and unwrap a mark over borrow-free content; the borrow cases are vacuous). -/
theorem lendAt_borrow : ∀ n, LendAt borrowAtom n := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by unfold Ochr.lendV; exact cleanInA_exhausted _,
      fun _ _ _ _ => by unfold Ochr.lendT; exact cleanInA_exhausted _⟩
  | succ n ih =>
    refine ⟨fun op v B hv => ?_, fun op t B ht => ?_⟩
    · have hpure : ∀ {B : MState} (w : Value), w.anyAtom borrowAtom = false →
          CleanInA B (pure w : M Value) (fun r _ => r.anyAtom borrowAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hL : ∀ (cs : List Value) B, Value.anyAtomList borrowAtom cs = false →
          CleanInA B (cs.mapM (lendV n op)) (fun r _ => Value.anyAtomList borrowAtom r = false) := fun cs B h =>
        (cleanInA_mapM_all (fun a B ha => hV op a B ha) cs B (anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => anyAtomList_false_iff.2 hr
      unfold Ochr.lendV
      rcases op with ⟨l, g⟩ | ⟨l, to⟩ | ⟨l, g⟩ <;> simp only <;> split
      all_goals first | exact hpure v hv | skip
      all_goals (cases v <;> simp only)
      all_goals first | exact hpure _ hv | skip
      all_goals simp only [Value.anyAtom, borrowAtom, Bool.or_eq_false_iff] at hv
      all_goals (try (simp at hv; done))
      -- one sub-value, rebuilt under a loan-free constructor (a mark's `if` split first)
      all_goals (try split) <;> first
        | (apply hpure; simp [Value.anyAtom, borrowAtom, hv.2]; done)
        | (refine cleanInA_bind (hV _ _ _ hv.2) fun w' _ _ hw' => ?_
           (try split) <;> (apply hpure; (try split) <;>
             simp [Value.anyAtom, borrowAtom, hw', lentTo_anyAtom' (P := borrowAtom) (fun _ _ => rfl) hw']); done)
        | (refine cleanInA_bind (hT _ _ _ hv.2) fun t' _ _ ht' => ?_
           apply hpure; simp only [Value.anyAtom, borrowAtom, ht', Bool.or_false]; done)
        | (refine cleanInA_bind (hL _ _ hv.2.1.1) fun cs' _ _ hcs' => cleanInA_bind (hT _ _ _ hv.2.1.2) fun t' _ _ ht' => ?_
           apply hpure
           first
             | simp only [Value.anyAtom, borrowAtom, hcs', ht', hv.2.2, Bool.or_false]
             | simp only [Value.anyAtom, borrowAtom, hcs', ht', hv.2.2, Bool.or_false]
           done)
        | (refine cleanInA_bind (hL _ _ hv.2.2) fun fs' _ _ hfs' => ?_
           apply hpure; simp only [Value.anyAtom, borrowAtom, hv.2.1, hfs', Bool.or_false]; done)
    · have hpure : ∀ {B : MState} (w : Term), w.anyAtom borrowAtom = false →
          CleanInA B (pure w : M Term) (fun r _ => r.anyAtom borrowAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hLT : ∀ (ts : List Term) B, Term.anyAtomList borrowAtom ts = false →
          CleanInA B (ts.mapM (lendT n op)) (fun r _ => Term.anyAtomList borrowAtom r = false) := fun ts B h =>
        (cleanInA_mapM_all (fun a B ha => hT op a B ha) ts B (Term.anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => Term.anyAtomList_false_iff.2 hr
      have hA : ∀ (as : List (Hint × Term)) B, Term.anyAtomArms borrowAtom as = false →
          CleanInA B (as.mapM fun (x : Hint × Term) => do pure (x.1, ← lendT n op x.2))
            (fun r _ => Term.anyAtomArms borrowAtom r = false) := fun as B h =>
        (cleanInA_mapM_all (R := fun x : Hint × Term => x.2.anyAtom borrowAtom = false)
          (S := fun x : Hint × Term => x.2.anyAtom borrowAtom = false)
          (fun a B ha => cleanInA_bind (hT op a.2 B ha) fun r _ _ hr => cleanInA_pure _ fun _ _ => hr)
          as B (Term.anyAtomArms_false_iff.1 h)).post' fun _ _ hr => Term.anyAtomArms_false_iff.2 hr
      unfold Ochr.lendT
      cases t <;> simp only <;> simp only [Term.anyAtom, Bool.or_eq_false_iff] at ht
      all_goals first | (apply hpure; simp_all [Term.anyAtom]; done) | skip
      all_goals (repeat (first
        | refine cleanInA_bind (hV _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hT _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hLT _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hA _ _ (by simp_all)) fun _ _ _ _ => ?_))
      all_goals (apply hpure; simp_all [Term.anyAtom])

/-- **Lending keeps a closure's loan-freeness** (mc5, F8's clause through lending): no closure or Π-type in the result
holds a loan or a mark where none did in the argument (a closure's rebuilt captures and code are loan-free by
`lendAt_loan`). -/
theorem lendAt_clos : ∀ n, LendAt closAtom n := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by unfold Ochr.lendV; exact cleanInA_exhausted _,
      fun _ _ _ _ => by unfold Ochr.lendT; exact cleanInA_exhausted _⟩
  | succ n ih =>
    refine ⟨fun op v B hv => ?_, fun op t B ht => ?_⟩
    · have hpure : ∀ {B : MState} (w : Value), w.anyAtom closAtom = false →
          CleanInA B (pure w : M Value) (fun r _ => r.anyAtom closAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hL : ∀ (cs : List Value) B, Value.anyAtomList closAtom cs = false →
          CleanInA B (cs.mapM (lendV n op)) (fun r _ => Value.anyAtomList closAtom r = false) := fun cs B h =>
        (cleanInA_mapM_all (fun a B ha => hV op a B ha) cs B (anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => anyAtomList_false_iff.2 hr
      have hLL : ∀ (cs : List Value) B, Value.anyAtomList closAtom cs = false → Value.anyAtomList loanAtom cs = false →
          CleanInA B (cs.mapM (lendV n op))
            (fun r _ => Value.anyAtomList closAtom r = false ∧ Value.anyAtomList loanAtom r = false) := fun cs B h h' =>
        cleanInA_and' (hL cs B h) ((cleanInA_mapM_all (fun a B ha => (lendAt_loan n).1 op a B ha) cs B
          (anyAtomList_false_iff.1 h')).post' fun _ _ hr => anyAtomList_false_iff.2 hr)
      have hTL : ∀ (t : Term) B, t.anyAtom closAtom = false → t.anyAtom loanAtom = false →
          CleanInA B (lendT n op t) (fun r _ => r.anyAtom closAtom = false ∧ r.anyAtom loanAtom = false) :=
        fun t B h h' => cleanInA_and' (hT op t B h) ((lendAt_loan n).2 op t B h')
      unfold Ochr.lendV
      rcases op with ⟨l, g⟩ | ⟨l, to⟩ | ⟨l, g⟩ <;> simp only <;> split
      all_goals first | exact hpure v hv | skip
      all_goals (cases v <;> simp only)
      all_goals first | exact hpure _ hv | skip
      all_goals simp only [Value.anyAtom, Bool.or_eq_false_iff] at hv
      -- one sub-value, rebuilt under a loan-free constructor (a mark's `if` split first)
      all_goals (try split) <;> first
        | (apply hpure; simp [Value.anyAtom, closAtom, hv.2]; done)
        | (refine cleanInA_bind (hV _ _ _ hv.2) fun w' _ _ hw' => ?_
           (try split) <;> (apply hpure; (try split) <;>
             simp [Value.anyAtom, closAtom, hw', lentTo_anyAtom' (P := closAtom) (fun _ _ => rfl) hw']); done)
        | (refine cleanInA_bind (hT _ _ _ hv.2) fun t' _ _ ht' => ?_
           apply hpure; simp only [Value.anyAtom, closAtom, ht', Bool.or_false]; done)
        | (have hc : closAtom _ = false := hv.1
           simp only [closAtom, Bool.or_eq_false_iff] at hc
           refine cleanInA_bind (hLL _ _ hv.2.1.1 hc.1.1) fun cs' _ _ hcs' =>
             cleanInA_bind (hTL _ _ hv.2.1.2 hc.1.2) fun t' _ _ ht' => ?_
           apply hpure
           simp only [Value.anyAtom, closAtom, hcs'.1, hcs'.2, ht'.1, ht'.2, hc.2, hv.2.2, Bool.or_false]
           done)
        | (refine cleanInA_bind (hL _ _ hv.2.2) fun fs' _ _ hfs' => ?_
           apply hpure; simp only [Value.anyAtom, closAtom, hv.2.1, hfs', Bool.or_false]; done)
    · have hpure : ∀ {B : MState} (w : Term), w.anyAtom closAtom = false →
          CleanInA B (pure w : M Term) (fun r _ => r.anyAtom closAtom = false) :=
        fun w hw => cleanInA_pure _ fun _ _ => hw
      have hV := ih.1
      have hT := ih.2
      have hLT : ∀ (ts : List Term) B, Term.anyAtomList closAtom ts = false →
          CleanInA B (ts.mapM (lendT n op)) (fun r _ => Term.anyAtomList closAtom r = false) := fun ts B h =>
        (cleanInA_mapM_all (fun a B ha => hT op a B ha) ts B (Term.anyAtomList_false_iff.1 h)).post'
          fun _ _ hr => Term.anyAtomList_false_iff.2 hr
      have hA : ∀ (as : List (Hint × Term)) B, Term.anyAtomArms closAtom as = false →
          CleanInA B (as.mapM fun (x : Hint × Term) => do pure (x.1, ← lendT n op x.2))
            (fun r _ => Term.anyAtomArms closAtom r = false) := fun as B h =>
        (cleanInA_mapM_all (R := fun x : Hint × Term => x.2.anyAtom closAtom = false)
          (S := fun x : Hint × Term => x.2.anyAtom closAtom = false)
          (fun a B ha => cleanInA_bind (hT op a.2 B ha) fun r _ _ hr => cleanInA_pure _ fun _ _ => hr)
          as B (Term.anyAtomArms_false_iff.1 h)).post' fun _ _ hr => Term.anyAtomArms_false_iff.2 hr
      unfold Ochr.lendT
      cases t <;> simp only <;> simp only [Term.anyAtom, Bool.or_eq_false_iff] at ht
      all_goals first | (apply hpure; simp_all [Term.anyAtom]; done) | skip
      all_goals (repeat (first
        | refine cleanInA_bind (hV _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hT _ _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hLT _ _ (by simp_all)) fun _ _ _ _ => ?_
        | refine cleanInA_bind (hA _ _ (by simp_all)) fun _ _ _ _ => ?_))
      all_goals (apply hpure; simp_all [Term.anyAtom])

/-! ## "Clean" is four `LendStable` atom tests -/

theorem lendStable_abs (σ : Nat) : LendStable (· == .abs σ) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem lendStable_ref : LendStable refAtom :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem lendStable_sensLoan : LendStable sensLoanAtom :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem lendStable_rd : LendStable rdAtom :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem loanMisplaced_eq (v : Value) :
    v.loanMisplaced = (v.anyAtom sensLoanAtom || v.anyAtom rdAtom || v.anyAtom closAtom) := rfl

/-- **"Clean" is kept by any change that keeps every `LendStable` atom test false.** -/
theorem ValClean.of_stable {n : Nat} {v r : Value} (hv : ValClean n v)
    (h : ∀ P, LendStable P → v.anyAtom P = false → r.anyAtom P = false)
    (hc : v.anyAtom closAtom = false → r.anyAtom closAtom = false) : ValClean n r := by
  obtain ⟨ha, hr, hl⟩ := hv
  refine ⟨fun σ hσ => ?_, ?_, ?_⟩
  · refine Nat.lt_of_not_le fun hle => ?_
    have : v.hasAbs σ = false := by
      cases e : v.hasAbs σ
      · rfl
      · exact absurd (ha σ e) (Nat.not_lt.2 hle)
    have := h _ (lendStable_abs σ) this
    simp only [Value.hasAbs] at hσ
    rw [this] at hσ; cases hσ
  · rw [refMisplaced_eq_refAtom] at *; exact h _ lendStable_ref hr
  · rw [loanMisplaced_eq] at *
    simp only [Bool.or_eq_false_iff] at *
    exact ⟨⟨h _ lendStable_sensLoan hl.1.1, h _ lendStable_rd hl.1.2⟩, hc hl.2⟩

/-- **The leaf `lendV`**: from a clean state grown from `A`, at a value clean at `A`'s counter, the state is kept clean
(it is not changed) and the result is clean. -/
theorem cleanInA_lendV (n : Nat) (op : LendOp) {v : Value} {A : MState} (hv : ValClean A.absTy.size v) :
    CleanInA A (lendV n op v) (fun r s' => ValClean s'.absTy.size r) := by
  intro s f l r s' f' l' hs e
  have key : ∀ P, LendStable P → v.anyAtom P = false → r.anyAtom P = false :=
    fun P hP hvP => ((lendAt P hP n).1 op v A hvP s f l r s' f' l' hs e).2
  have hA := ((lendAt _ lendStable_ref n).1 op v A hv.2.1 s f l r s' f' l' hs e).1
  exact ⟨hA, (hv.mono hA.le).of_stable key fun hc => ((lendAt_clos n).1 op v A hc s f l r s' f' l' hs e).2⟩

/-- **A lend keeps a root borrow at the root** (mc13, design (α), mc12's REAL item (2)): no borrow below the root before,
none after. A borrow is relabelled in place (`.into`) over its lent content, which holds no borrow (`lendAt_borrow`);
any other value holds none at all and keeps none. -/
theorem cleanInA_lendV_bbr (n : Nat) (op : LendOp) {v : Value} {A : MState} (hb : v.borrowBelowRoot = false) :
    CleanInA A (lendV n op v) (fun r _ => r.borrowBelowRoot = false) := by
  cases v with
  | borrow m w =>
    have hw : w.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb
    cases n with
    | zero => unfold Ochr.lendV; exact cleanInA_exhausted _
    | succ n =>
      unfold Ochr.lendV
      rcases op with ⟨l, g⟩ | ⟨l, to⟩ | ⟨l, g⟩ <;> simp only <;> split
      all_goals first | exact cleanInA_pure _ fun _ _ => hb | skip
      all_goals (refine cleanInA_bind ((lendAt_borrow n).1 _ w A hw) fun w' _ _ hw' => cleanInA_pure _ fun _ _ => ?_)
      all_goals simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hw'
  | _ =>
    exact ((lendAt_borrow n).1 op _ A (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)).post'
      fun r _ h => bbr_of_noBorrow h

end Ochr.Meaning.Steps.Form.Master
