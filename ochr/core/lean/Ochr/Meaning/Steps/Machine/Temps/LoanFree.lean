import Ochr.Meaning.Steps.Machine.Temps.Kept
import Ochr.Meaning.Steps.Machine.StepInv

/-!
# The temporaries' fact, corollary (i): a waiting value holding no loan and no mark still holds none (mc9)

Each of the five named rewrites (`TStep`) keeps a value loan- and mark-free (`LF`): the state-free ones by their code
(lending, a borrow's remainder, a borrow's content set to a fresh unknown, a fill `loan_ℓ := c` of a value with no
loan), the two that read the run's state (`substV`, `renormV`: a re-run that comes back a recorded neutral is expanded
from the refinements' records, `canonNeutral`'s `expandRefs`) from the anchor's state, whose records hold none
(`RefsLF`, carried by the witness: RULING-mc9-4 (a)), and `mkEqM` by D173's test at its `.tEq A a b` (`mkEqMLoanFree`,
a theorem: mc9's stand-in, RULING-mc9-4 (b), discharged at the merge of D173).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- A successful run of `mkEqM`, from any state and at any arguments, returns a value holding no loan and no mark (was
mc9's named stand-in, RULING-mc9-4 (b); a THEOREM since D173, `mkEqMLoanFree` below). -/
def MkEqMLoanFree : Prop := ∀ nf A a b, RetK (Ochr.mkEqM nf A a b) LF

theorem lf_mkAnd {p q : Value} (hp : LF p) (hq : LF q) : LF (mkAnd p q) := by
  unfold mkAnd; split
  · exact hq
  · exact hp
  · simp only [LF, Value.hasLoanOrMark, Value.anyAtom, Value.anyAtomList] at hp hq ⊢
    simp [hp, hq]

theorem lf_andList : ∀ {es : List Value}, (∀ e ∈ es, LF e) → LF (andList es)
  | [], _ => rfl
  | [e], h => h e (by simp)
  | e :: e' :: es, h => by
    simp only [andList]
    exact lf_mkAnd (h e (by simp)) (lf_andList fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- D173's test passed: the equation holds no loan and no mark. -/
theorem lf_tEq_of {A a b : Value} (h : ¬(A.hasLoanOrMark || a.hasLoanOrMark || b.hasLoanOrMark) = true) :
    LF (.tEq A a b) := by
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Value.hasLoanOrMark] at h
  simp only [LF, Value.hasLoanOrMark, Value.anyAtom, h.1.1, h.1.2, h.2, Bool.or_false]

/-- D177's form of D173's test (main, mc12's merge): the walk looks for a borrow too, so the equation it lets through holds
no loan and no mark a fortiori. -/
theorem lf_tEq_of_lmb {A a b : Value}
    (h : ¬(A.hasLoanMarkOrBorrow || a.hasLoanMarkOrBorrow || b.hasLoanMarkOrBorrow) = true) : LF (.tEq A a b) := by
  have m : ∀ v : Value, v.hasLoanOrMark = true → v.hasLoanMarkOrBorrow = true := fun v e =>
    Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) v e
  refine lf_tEq_of fun h' => h ?_
  simp only [Bool.or_eq_true] at h' ⊢
  rcases h' with (h' | h') | h'
  · exact .inl (.inl (m _ h'))
  · exact .inl (.inr (m _ h'))
  · exact .inr (m _ h')

theorem RetK.err_bind_lf {α β : Type} {m : String} {k : α → M β} {P : β → Prop} : RetK (err m >>= k) P :=
  RetK.bind_of (Q := fun _ => False) RetK.err' fun _ h => h.elim

/-- An `if` whose branches see the condition (a test's exit, without splitting the matches inside its condition). -/
private theorem retK_ite_dep {α : Type} {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : c → RetK x P)
    (hy : ¬c → RetK y P) : RetK (if c then x else y) P := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

set_option maxHeartbeats 2000000 in
/-- **`mkEqM` returns no loan and no mark** (D173, by fuel induction over its return paths): `⊥` against a value and
distinct constructors (`vFalse`), convertible sides (`vTrue`), `S` against `S` (the recursive call), [Eq-inj]
(`andList` of the recursive calls), and the final `Eq(A, a, b)`, which D173 tests. -/
theorem mkEqMLoanFree : MkEqMLoanFree := by
  intro nf
  induction nf with
  | zero => intro A a b; unfold Ochr.mkEqM; exact RetK.exhausted'
  | succ n ih =>
    intro A a b
    unfold Ochr.mkEqM
    simp only
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind_lf
      | exact RetK.pure' (rfl : LF vTrue)
      | exact RetK.pure' (rfl : LF vFalse)
      | exact ih _ _ _
      | exact RetK.bind_of (retK_mapM_all (Q := LF) fun x _ => by obtain ⟨T, v, w⟩ := x; exact ih T v w)
          fun eqs heqs => RetK.pure' (lf_andList heqs)
      | exact RetK.pure' (lf_tEq_of ‹_›)
      | exact RetK.pure' (lf_tEq_of_lmb ‹_›)
      | refine retK_ite_dep (fun _ => ?_) (fun _ => ?_)
      | refine RetK.bind' fun _ => ?_
      | split

/-- A term holds no loan and no mark (its embedded values). -/
abbrev TLF (t : Term) : Prop := t.hasLoanOrMark = false

/-! ## The state-free rewrites -/

theorem lf_takeBorrow {l : Nat} : ∀ (v : Value) {c v' : Value}, LF v → v.takeBorrow l = some (c, v') → LF v' := by
  intro v c v' hv h
  cases v with
  | borrow m w =>
    simp only [Value.takeBorrow] at h
    have hw : LF w := by simpa [LF, Value.hasLoanOrMark, Value.anyAtom] using hv
    split at h
    · cases h; rfl
    · obtain ⟨⟨c₁, w₁⟩, h₁, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      simpa [LF, Value.hasLoanOrMark, Value.anyAtom] using lf_takeBorrow w hw h₁
  | succ w =>
    simp only [Value.takeBorrow] at h
    obtain ⟨⟨c₁, w₁⟩, h₁, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact LF.succ.mpr (lf_takeBorrow w (LF.succ.mp hv) h₁)
  | _ => simp [Value.takeBorrow] at h

theorem lf_setBorrowContent {l : Nat} {c : Value} (hc : LF c) : ∀ (v : Value), LF v → LF (v.setBorrowContent l c) := by
  intro v hv
  cases v with
  | borrow m w =>
    have hw : LF w := by simpa [LF, Value.hasLoanOrMark, Value.anyAtom] using hv
    simp only [Value.setBorrowContent]
    split
    · simpa [LF, Value.hasLoanOrMark, Value.anyAtom] using hc
    · simpa [LF, Value.hasLoanOrMark, Value.anyAtom] using lf_setBorrowContent hc w hw
  | succ w =>
    simp only [Value.setBorrowContent]
    exact LF.succ.mpr (lf_setBorrowContent hc w (LF.succ.mp hv))
  | _ => simpa [Value.setBorrowContent] using hv

theorem retK_absOf_lf (nf : Nat) (T : Value) : RetK (Ochr.absOf nf T) LF := by
  rcases nf with _ | n
  · unfold Ochr.absOf; exact RetK.exhausted'
  · unfold Ochr.absOf; exact RetK.bind' fun _ => RetK.pure' rfl

theorem RetK.of_ret {α : Type} {x : M α} {P : α → Prop} {a : α} (h : RetK x P) (hr : Ret x a) : P a := by
  obtain ⟨s, f, l, s', f', l', e⟩ := hr
  exact h.run s f l a s' f' l' e

theorem tanyAtomList_false {P : Value → Bool} {xs : List Term} :
    Term.anyAtomList P xs = false ↔ ∀ x ∈ xs, x.anyAtom P = false := by
  induction xs with
  | nil => simp [Term.anyAtomList]
  | cons a as ih => simp [Term.anyAtomList, ih]

theorem tanyAtomArms_false {P : Value → Bool} {xs : List (Hint × Term)} :
    Term.anyAtomArms P xs = false ↔ ∀ x ∈ xs, x.2.anyAtom P = false := by
  induction xs with
  | nil => simp [Term.anyAtomArms]
  | cons a as ih => obtain ⟨h, a⟩ := a; simp [Term.anyAtomArms, ih]

theorem anyAtomRd_false {P : Value → Bool} {xs : List (DeclInfo × Value)} :
    Value.anyAtomRd P xs = false ↔ ∀ x ∈ xs, x.2.anyAtom P = false := by
  induction xs with
  | nil => simp [Value.anyAtomRd]
  | cons a as ih => obtain ⟨h, a⟩ := a; simp [Value.anyAtomRd, ih]

/-- Close a loan-freedom goal from the loan-freedom hypotheses (constructors taken apart). -/
macro "lfs" : tactic => `(tactic| (simp_all only [LF, TLF, Value.hasLoanOrMark, Term.hasLoanOrMark,
    Value.anyAtom, Term.anyAtom, Bool.false_or, Bool.or_false, Bool.or_eq_false_iff, anyAtomList_false,
    tanyAtomList_false, tanyAtomArms_false, anyAtomRd_false, Bool.true_or, Bool.or_true, true_and, and_true,
    reduceCtorEq, implies_true, and_self]; done))

/-- One step of the loan-freedom walk over a value-level rewrite (`ihV`, `ihT`: its own pair at the fuel below). -/
macro "lf_step" ihV:ident ihT:ident : tactic => `(tactic| first
  | exact RetK.exhausted'
  | exact RetK.err'
  | exact RetK.pure' (by lfs)
  | (refine RetK.bind_of ($ihV _ (by lfs)) fun _ _ => ?_)
  | (refine RetK.bind_of ($ihT _ (by lfs)) fun _ _ => ?_)
  | (refine RetK.bind_of (retK_mapM_all fun _ hx => $ihV _ (by lfs)) fun _ _ => ?_)
  | (refine RetK.bind_of (retK_mapM_all fun _ hx => $ihT _ (by lfs)) fun _ _ => ?_)
  | (refine RetK.bind_of (retK_mapM_all (Q := fun p : Hint × Term => TLF p.2) fun _ hx => ?_) fun _ _ => ?_)
  | (exfalso; lfs)
  | split
  | (dsimp only))

/-- Lending keeps a value with no loan and no mark so: it rewrites loans, marks and borrows' labels only. -/
theorem lf_lend (op : LendOp) : ∀ nf, (∀ v, LF v → RetK (Ochr.lendV nf op v) LF) ∧
    (∀ t, TLF t → RetK (Ochr.lendT nf op t) TLF)
  | 0 => ⟨fun v _ => by unfold Ochr.lendV; exact RetK.exhausted', fun t _ => by unfold Ochr.lendT; exact RetK.exhausted'⟩
  | nf + 1 => by
    obtain ⟨ihV, ihT⟩ := lf_lend op nf
    refine ⟨fun v hv => ?_, fun t ht => ?_⟩
    · unfold Ochr.lendV
      repeat lf_step ihV ihT
    · unfold Ochr.lendT
      repeat lf_step ihV ihT

/-! ## The rewrites that read the state: from a state whose records hold no loan and no mark -/

theorem RetKR.of_retK {α : Type} {x : M α} {Q : α → Prop} (h : RetK x Q) : RetKR x Q :=
  ⟨fun s f l a s' f' l' _ e => h.run s f l a s' f' l' e⟩

theorem refsLF_of_keeps {α : Type} {x : M α} (hx : TKeeps x) {s f l a s' f' l'} (hs : RefsLF s)
    (e : runAll x s f l = ((.ok (.ok (a, s')), f'), l')) : RefsLF s' :=
  (hx s (prof s) (prof s) s f l a s' f' l' ⟨rfl, PLe.refl _, RelBelow.refl _ _, hs⟩ e).2.2.2

/-- A bind whose first computation keeps the temporaries' role (so the records stay loan-free across it). -/
theorem RetKR.bind_keeps {α β : Type} {x : M α} {k : α → M β} {Q : α → Prop} {R : β → Prop} (hk : TKeeps x)
    (h1 : RetKR x Q) (h2 : ∀ a, Q a → RetKR (k a) R) : RetKR (x >>= k) R := by
  constructor
  intro s f l b s' f' l' hs e
  rw [runAll_bind] at e
  revert e
  rcases e₀ : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e
    exact (h2 a (h1.run s f l a s₁ f₁ l₁ hs e₀)).run s₁ f₁ l₁ b s' f' l' (refsLF_of_keeps hk hs e₀) e

theorem RetKR.get_bind {α : Type} {k : MState → M α} {R : α → Prop} (h : ∀ s, RefsLF s → RetKR (k s) R) :
    RetKR (get >>= k) R :=
  ⟨fun s f l a s' f' l' hs e => (h s hs).run s f l a s' f' l' hs e⟩

theorem retKR_mapM_all {α β : Type} {xs : List α} {f : α → M β} {Q : β → Prop} (hk : ∀ x ∈ xs, TKeeps (f x))
    (hf : ∀ x ∈ xs, RetKR (f x) Q) : RetKR (xs.mapM f) (fun ys => ∀ y ∈ ys, Q y) := by
  induction xs with
  | nil => exact RetKR.of_retK (RetK.pure' (by simp))
  | cons a as ih =>
    rw [List.mapM_cons]
    have hka : TKeeps (f a) := hk a List.mem_cons_self
    have hkas : TKeeps (as.mapM f) := fun s₀ F P => tin_mapM_list_mem as fun x h => hk x (List.mem_cons_of_mem _ h) s₀ F P
    refine RetKR.bind_keeps hka (hf a List.mem_cons_self) fun b hb => ?_
    refine RetKR.bind_keeps hkas (ih (fun x h => hk x (List.mem_cons_of_mem _ h))
      (fun x h => hf x (List.mem_cons_of_mem _ h))) fun bs hbs => RetKR.of_retK (RetK.pure' ?_)
    intro y hy
    rcases List.mem_cons.mp hy with e | hy'
    · rw [e]; exact hb
    · exact hbs y hy'

/-- After `restoreKeep saved` the records are `saved`'s. -/
theorem retK_restoreKeep_bind {α : Type} {saved : MState} (hs : RefsLF saved) {k : PUnit → M α} {R : α → Prop}
    (hk : ∀ u, RetKR (k u) R) : RetK (restoreKeep saved >>= k) R := by
  constructor
  intro s f l a s' f' l' e
  rw [runAll_bind] at e
  revert e
  rcases e₀ : runAll (restoreKeep saved) s f l with ⟨⟨e₁ | e₁ | ⟨u, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e
    have hs₁ : RefsLF s₁ := by unfold restoreKeep at e₀; cases e₀; exact hs
    exact (hk u).run s₁ f₁ l₁ a s' f' l' hs₁ e

/-- `canonNeutral`: a recorded neutral's refined value is expanded from the records. -/
theorem lf_canonNeutral (v : Value) (hv : LF v) : RetKR (Ochr.canonNeutral v) LF := by
  unfold Ochr.canonNeutral
  split
  · refine RetKR.bind_keeps (Q := fun _ => True) (fun s₀ F P => by unfold neutralLookup; tin_go)
      ⟨fun _ _ _ _ _ _ _ _ _ => trivial⟩ fun o _ => ?_
    split
    · exact RetKR.get_bind fun s hs => RetKR.of_retK (retK_expandRefs_lf _ hs rfl)
    · exact RetKR.of_retK (RetK.pure' hv)
  · exact RetKR.of_retK (RetK.pure' hv)

/-- D176: a value refused by `hasLoanMarkOrBorrow` holds no loan and no mark (its atoms include `hasLoanOrMark`'s). -/
theorem lf_of_not_lmb {v : Value} (h : ¬ v.hasLoanMarkOrBorrow = true) : LF v := by
  cases e : v.hasLoanOrMark with
  | false => exact e
  | true =>
    have : v.hasLoanMarkOrBorrow = true :=
      Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) v e
    exact absurd this h

/-- **`nfSealed` returns a value with no loan and no mark** from a text with none: the text with a hole is left as it
is; a completed re-run is tested (D163); a stuck one is `⌈t⌉`, or the recorded neutral's refined value, expanded from
the records `restoreKeep` puts back (the start's, loan-free). -/
theorem lf_nfSealed (nf : Nat) (t : Term) (ht : TLF t) : RetKR (Ochr.nfSealed nf t) LF := by
  rcases nf with _ | n
  · unfold Ochr.nfSealed; exact RetKR.of_retK RetK.exhausted'
  unfold Ochr.nfSealed
  split
  · exact RetKR.of_retK (RetK.bind' fun _ => RetK.pure' (by lfs))
  refine RetKR.get_bind fun saved hsaved => ?_
  dsimp only
  split
  · exact RetKR.of_retK (RetK.bind_of (RetK.exhausted' (P := fun _ => False)) fun _ h => h.elim)
  refine RetKR.of_retK (RetK.bind' fun _ => RetK.bind' fun r => retK_restoreKeep_bind hsaved fun _ => ?_)
  split
  · rename_i v
    refine RetKR.of_retK ?_
    repeat (first
      | exact RetK.bind_of (RetK.err' (P := fun _ => False)) fun _ h => h.elim
      | exact RetK.pure' (by simpa using ‹¬v.hasLoanOrMark = true›)
      | exact RetK.pure' (lf_of_not_lmb ‹_›)
      | split)
  · exact lf_canonNeutral _ (by lfs)

theorem lf_r_of_exact {x r : Value} (hxr : (∃ l, x = .loan l) ∨ LF r) {w : Value} (hw : LF w)
    (he : w.exact x = true) : LF r := by
  rcases hxr with ⟨l, rfl⟩ | hr
  · exfalso; cases w <;> simp_all [Value.exact, LF, Value.hasLoanOrMark, Value.anyAtom]
  · exact hr

/-- One step of the loan-freedom walk over a rewrite that runs the evaluator (`kV`, `kT`, ... its callees' roles). -/
macro "lfr_step" ihV:ident ihT:ident kV:ident kT:ident : tactic => `(tactic| first
  | exact RetKR.of_retK RetK.exhausted'
  | exact RetKR.of_retK RetK.err'
  | exact RetKR.of_retK (RetK.pure' (by lfs))
  | (refine RetKR.bind_keeps (fun s₀ F P => $kV _ s₀ F P) ($ihV _ (by lfs)) fun _ _ => ?_)
  | (refine RetKR.bind_keeps (fun s₀ F P => $kT _ s₀ F P) ($ihT _ (by lfs)) fun _ _ => ?_)
  | (refine RetKR.bind_keeps (fun s₀ F P => tin_mapM_list_mem _ fun a _ => $kV a s₀ F P)
      (retKR_mapM_all (fun a _ s₀ F P => $kV a s₀ F P) fun a ha => $ihV _ (by lfs)) fun _ _ => ?_)
  | (refine RetKR.bind_keeps (fun s₀ F P => tin_mapM_list_mem _ fun a _ => $kT a s₀ F P)
      (retKR_mapM_all (fun a _ s₀ F P => $kT a s₀ F P) fun a ha => $ihT _ (by lfs)) fun _ _ => ?_)
  | (refine RetKR.bind_keeps (fun s₀ F P => tin_mapM_list_mem _ fun p _ => by rcases p with ⟨d, T⟩; tin_go)
      (retKR_mapM_all (Q := fun p : DeclInfo × Value => LF p.2) (fun p _ s₀ F P => by rcases p with ⟨d, T⟩; tin_go)
        fun p hp => ?_) fun _ _ => ?_)
  | (refine RetKR.bind_keeps (fun s₀ F P => tin_mapM_list_mem _ fun p _ => by rcases p with ⟨d, T⟩; tin_go)
      (retKR_mapM_all (Q := fun p : Hint × Term => TLF p.2) (fun p _ s₀ F P => by rcases p with ⟨d, T⟩; tin_go)
        fun p hp => ?_) fun _ _ => ?_)
  | (exfalso; lfs)
  | split
  | (dsimp only))

set_option maxHeartbeats 4000000 in
/-- **Substitution keeps a value with no loan and no mark so** (a fill `loan_ℓ := c` of such a value finds no `loan_ℓ`;
a refinement's value holds none), from a state whose records hold none: `nfSealed` by `lf_nfSealed`, `mkEqM` by the
theorem `mkEqMLoanFree` (D173), the callees' roles (`hT`) carrying the records across. -/
theorem lf_subst (hT : MachineTempsAll) (x r : Value) (hxr : (∃ l, x = .loan l) ∨ LF r) :
    ∀ nf, (∀ v, LF v → RetKR (Ochr.substV nf x r v) LF) ∧ (∀ t, TLF t → RetKR (Ochr.substT nf x r t) TLF)
  | 0 => ⟨fun v _ => by unfold Ochr.substV; exact RetKR.of_retK RetK.exhausted',
      fun t _ => by unfold Ochr.substT; exact RetKR.of_retK RetK.exhausted'⟩
  | nf + 1 => by
    obtain ⟨ihV, ihT⟩ := lf_subst hT x r hxr nf
    have kV : ∀ w s₀ F P, TIn s₀ F P F P (Ochr.substV nf x r w) := fun w => (hT nf).substV x r w
    have kT : ∀ t s₀ F P, TIn s₀ F P F P (Ochr.substT nf x r t) := fun t => (hT nf).substT x r t
    have kN : ∀ t s₀ F P, TIn s₀ F P F P (Ochr.nfSealed nf t) := fun t => (hT nf).nfSealed t
    have kE : ∀ A a b s₀ F P, TIn s₀ F P F P (Ochr.mkEqM nf A a b) := fun A a b => (hT nf).mkEqM A a b
    have hrx : ∀ w, w.exact x = true → LF w → LF r := fun w he hw => lf_r_of_exact hxr hw he
    refine ⟨fun v hv => ?_, fun t ht => ?_⟩
    · unfold Ochr.substV
      repeat (first
        | exact RetKR.of_retK (RetK.pure' (hrx _ (by assumption) (by lfs)))
        | exact lf_nfSealed _ _ (by lfs)
        | exact RetKR.of_retK (mkEqMLoanFree _ _ _ _)
        | lfr_step ihV ihT kV kT)
    · unfold Ochr.substT
      repeat (first
        | lfr_step ihV ihT kV kT)

set_option maxHeartbeats 4000000 in
/-- **Renormalisation keeps a value with no loan and no mark so**, from a state whose records hold none: a re-run
(`lf_nfSealed`), a recorded neutral expanded from the records (`lf_canonNeutral`), `mkEqM` by `mkEqMLoanFree` (D173). -/
theorem lf_renorm (hT : MachineTempsAll) :
    ∀ nf, (∀ v, LF v → RetKR (Ochr.renormV nf v) LF) ∧ (∀ t, TLF t → RetKR (Ochr.renormT nf t) TLF)
  | 0 => ⟨fun v _ => by unfold Ochr.renormV; exact RetKR.of_retK RetK.exhausted',
      fun t _ => by unfold Ochr.renormT; exact RetKR.of_retK RetK.exhausted'⟩
  | nf + 1 => by
    obtain ⟨ihV, ihT⟩ := lf_renorm hT nf
    have kV : ∀ w s₀ F P, TIn s₀ F P F P (Ochr.renormV nf w) := fun w => (hT nf).renormV w
    have kT : ∀ t s₀ F P, TIn s₀ F P F P (Ochr.renormT nf t) := fun t => (hT nf).renormT t
    have kN : ∀ t s₀ F P, TIn s₀ F P F P (Ochr.nfSealed nf t) := fun t => (hT nf).nfSealed t
    refine ⟨fun v hv => ?_, fun t ht => ?_⟩
    · unfold Ochr.renormV
      repeat (first
        | (refine RetKR.bind_keeps (fun s₀ F P => kN _ s₀ F P) (lf_nfSealed _ _ (by lfs)) fun _ _ => ?_)
        | exact lf_canonNeutral _ (by lfs)
        | exact RetKR.of_retK (mkEqMLoanFree _ _ _ _)
        | lfr_step ihV ihT kV kT)
    · unfold Ochr.renormT
      repeat (first
        | lfr_step ihV ihT kV kT)

/-! ## Corollary (i) -/

/-- **One named rewrite keeps a value with no loan and no mark so.** -/
theorem TStep.lf (hT : MachineTempsAll) {v v' : Value} (h : TStep v v') (hv : LF v) : LF v' := by
  cases h with
  | subst nf x r hxr h =>
    obtain ⟨s, f, l, s', f', l', hs, e⟩ := h
    exact ((lf_subst hT x r hxr nf).1 v hv).run s f l _ s' f' l' hs e
  | lend nf op h =>
    obtain ⟨s, f, l, s', f', l', e⟩ := h
    exact ((lf_lend op nf).1 v hv).run s f l _ s' f' l' e
  | renorm nf h =>
    obtain ⟨s, f, l, s', f', l', hs, e⟩ := h
    exact ((lf_renorm hT nf).1 v hv).run s f l _ s' f' l' hs e
  | remainder l h => exact lf_takeBorrow v hv h
  | content nf l T σ _ hσ => exact lf_setBorrowContent (RetK.of_ret (retK_absOf_lf nf T) hσ) v hv

theorem TSteps.lf (hT : MachineTempsAll) {v v' : Value} (h : TSteps v v') (hv : LF v) :
    LF v' := by
  induction h with
  | refl => exact hv
  | tail _ h ih => exact h.lf hT ih

theorem tempAt_lt_prof {s : MState} {f i : Nat} {v : Value} (h : tempAt s f i = some v) : i < (prof s).getD f 0 := by
  obtain ⟨fr, hfr, hi⟩ := tempAt_some h
  have hf : f < s.env.size := by
    rcases Nat.lt_or_ge f s.env.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at hfr
  have e : (prof s).getD f 0 = fr.temps.size := by
    simp [prof, List.getD_eq_getElem?_getD, hfr]
  rw [e]
  exact (Array.getElem?_eq_some_iff.mp hi).1

/-- **Corollary (i)**: across a run of a function of the uniform role, from a state whose refinements' records hold no
loan and no mark, a temporary holding no loan and no mark is afterwards at the same frame and index and still holds
none. Nothing assumed but the proved third fact (`hT`, `machineTemps`); `mkEqM` by `mkEqMLoanFree` (D173). -/
theorem KeepsTemps.lf (hT : MachineTempsAll) {α : Type} {x : M α} (h : KeepsTemps x)
    {s : MState} {b : Nat} {a : α} {s' : MState} (hs : RefsLF s) (hr : Runs x s b a s') {f i : Nat} {v : Value}
    (hv : tempAt s f i = some v) (hlf : LF v) : ∃ v', tempAt s' f i = some v' ∧ LF v' := by
  obtain ⟨⟨-, hrel⟩, -⟩ := h s b a s' hs hr
  obtain ⟨v', hv', hst⟩ := hrel f i v (tempAt_lt_prof hv) hv
  exact ⟨v', hv', hst.lf hT hlf⟩

/-! ## The push…pop corollary: a value held across a run -/

theorem tempAt_of_back {s : MState} {w : Value} (h : (s.env[s.env.size - 1]!).temps.back? = some w) :
    ∃ fr, s.env[s.env.size - 1]? = some fr ∧ fr.temps.size ≠ 0 ∧
      tempAt s (s.env.size - 1) (fr.temps.size - 1) = some w := by
  cases e : s.env[s.env.size - 1]? with
  | none =>
    have : s.env[s.env.size - 1]! = default := by simp [getElem!_def, e]
    have hd : (default : Frame).temps = #[] := rfl
    rw [this, hd] at h; simp [Array.back?] at h
  | some fr =>
    have e' : s.env[s.env.size - 1]! = fr := by simp [getElem!_def, e]
    rw [e'] at h
    have hne : fr.temps.size ≠ 0 := by intro h0; simp [Array.back?, h0] at h
    refine ⟨fr, rfl, hne, ?_⟩
    simp only [tempAt, e, Option.bind_some]
    simpa [Array.back?] using h

/-- **A value held across a run** (`pushTemp v; x; popTemp`, D115's pattern at `&p` and the other exits): with `x` of
the uniform role, from a state whose records hold no loan and no mark, the value popped is the value pushed rewritten
by the named rewrites; so one holding no loan and no mark comes back holding none. -/
theorem push_run_pop_lf (hT : MachineTempsAll) {x : M Unit} (hx : TKeeps x) {v : Value}
    {T : Option Value} {site : String} (hv : LF v) {s s₁ s₂ s₃ : MState} {b₁ b₂ b₃ : Nat} {u : Unit} {w : Value}
    (hs : RefsLF s) (h1 : Runs (pushTemp v T site) s b₁ () s₁) (h2 : Runs x s₁ b₂ u s₂)
    (h3 : Runs popTemp s₂ b₃ w s₃) : LF w := by
  have e1 := runs_pushTemp_inv h1
  subst e1
  have hs₁ : RefsLF (s.withTempT v T) := hs
  obtain ⟨⟨hp, hrel⟩, -⟩ := TKeeps.keepsTemps hx _ _ _ _ hs₁ h2
  obtain ⟨hback, -⟩ := runs_popTemp_inv h3
  obtain ⟨fr₂, hfr₂, hne, hw⟩ := tempAt_of_back hback
  -- the frames agree in number and size
  have hsz : s₂.env.size = s.env.size := by
    have := congrArg List.length hp
    simpa [prof, MState.withTempT] using this
  have hP : ∀ f, (prof s₂).getD f 0 = (prof (s.withTempT v T)).getD f 0 := fun f => by rw [hp]
  rw [hsz] at hfr₂ hw
  have hlt : s.env.size - 1 < s.env.size := by
    have := (Array.getElem?_eq_some_iff.mp hfr₂).1; omega
  obtain ⟨fr, hfr⟩ : ∃ fr, s.env[s.env.size - 1]? = some fr := ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hsize : fr₂.temps.size = fr.temps.size + 1 := by
    have h₁ := hP (s.env.size - 1)
    rw [prof_getD, prof_getD, hfr₂] at h₁
    simpa [MState.withTempT, Array.getElem?_modify, hfr] using h₁
  have hv₁ : tempAt (s.withTempT v T) (s.env.size - 1) fr.temps.size = some v := by
    simp [tempAt, MState.withTempT, Array.getElem?_modify, hfr, Array.getElem?_push]
  have hi : fr.temps.size < (prof (s.withTempT v T)).getD (s.env.size - 1) 0 := by
    rw [prof_getD]; simp [MState.withTempT, Array.getElem?_modify, hfr]
  obtain ⟨v', hv', hst⟩ := hrel _ _ _ hi hv₁
  rw [hsize, Nat.add_sub_cancel] at hw
  rw [hw] at hv'
  cases hv'
  exact hst.lf hT hv

end Ochr.Meaning.Steps.Machine
