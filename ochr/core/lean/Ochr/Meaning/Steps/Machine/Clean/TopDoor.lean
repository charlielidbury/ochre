import Ochr.Meaning.Steps.Statements
import Ochr.Meaning.Steps.CleanDefs
import Ochr.Meaning.Steps.Machine.CheckItem

/-!
# The top level's side of F10's clause (mc6, 2026-12-08; RULING-mc6-2; D169, merged by mc7)

"Clean" asks every global to hold no loan and no mark (its value, its type, a function global's term: `GDefClean`, FINDING
F10). The checker's mutual block never writes a global, so its steps keep the clause for free; the top level writes
them, in `Check.checkDef`, and establishes the clause there: D169 (main c30c20eba) asserts it where a global is
recorded (an INTERNAL [Def] error: the constant's type and value, a function's term). mc6 carried it as a named stand-in;
since the merge it is the theorem `checkDefRecordsClean`, by unfolding `checkDef` at the three tests (a peel as
`runs_checkDef_tables`, `CheckItem.lean`). Consumed by the top level's proof of a clean state after a definition (not yet
written).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Machine

/-- A successful `checkDef` records only globals holding no loan and no mark: the value, the type, and a function
global's term (`fn?`). Was mc6's stand-in for D169 (FINDING F10, RULING-mc6-2); since D169 merged, proved
(`checkDefRecordsClean`). -/
def CheckDefRecordsClean : Prop :=
  ∀ (d : Def) (st : MState) (b : Nat) (st' : MState), Runs (Ochr.checkDef d) st b () st' →
    ∀ g ∈ st'.globals, g ∉ st.globals →
      g.val.anyAtom loanAtom = false ∧ g.ty.anyAtom loanAtom = false ∧
        ∀ f, g.fn? = some f → f.anyAtom loanAtom = false

/-- A global holding no loan and no mark, as `CheckDefRecordsClean` reads it. -/
def GNoLoan (g : GDef) : Prop :=
  g.val.anyAtom loanAtom = false ∧ g.ty.anyAtom loanAtom = false ∧ ∀ f, g.fn? = some f → f.anyAtom loanAtom = false

theorem value_noLoan_of_test {v : Value} (h : ¬ v.hasLoanOrMark = true) : v.anyAtom loanAtom = false := by
  have e : v.hasLoanOrMark = v.anyAtom loanAtom := by unfold Value.hasLoanOrMark; congr 1
  rw [← e]; simpa using h

theorem term_noLoan_of_test {t : Term} (h : ¬ t.hasLoanOrMark = true) : t.anyAtom loanAtom = false := by
  have e : t.hasLoanOrMark = t.anyAtom loanAtom := by unfold Term.hasLoanOrMark; congr 1
  rw [← e]; simpa using h

/-- A function global's stored type is built from its term's written domains and codomain: its atoms are among the
term's (D169's one test covers both). -/
theorem piTy_noLoan_of_fix {f : Hint} {hs : List Hint} {ds : List Term} {c : Term} {dec : Option Nat} {b : Term}
    (h : (Term.fix f hs ds c dec b).anyAtom loanAtom = false) :
    (Value.tPi [] (.pi hs ds c) []).anyAtom loanAtom = false := by
  rw [Value.anyAtom.eq_def]
  simp only [Term.anyAtom, Value.anyAtomList, Value.anyAtomRd, Bool.or_eq_false_iff] at h ⊢
  exact ⟨rfl, ⟨trivial, h.1.1, h.1.2⟩, trivial⟩

theorem gfn_noLoan (n : String) : (Value.gfn n).anyAtom loanAtom = false := by
  rw [Value.anyAtom.eq_def]; rfl

/-- A function global as `checkDef` builds it (its type the written Π-type, its term the `fix`, its value its name) holds
no loan and no mark when its term holds none (D169's one test). -/
theorem fnG_noLoan {f : Hint} {hs : List Hint} {ds : List Term} {c : Term} {dec : Option Nat} {bd : Term} {g : GDef}
    (hft : (Term.fix f hs ds c dec bd).anyAtom loanAtom = false) {n : String}
    (hty : g.ty = .tPi [] (.pi hs ds c) []) (hfn : g.fn? = some (.fix f hs ds c dec bd)) (hval : g.val = .gfn n) :
    GNoLoan g := by
  refine ⟨by rw [hval]; exact gfn_noLoan n, by rw [hty]; exact piTy_noLoan_of_fix hft, fun t ht => ?_⟩
  rw [hfn] at ht; cases ht; exact hft

set_option maxHeartbeats 8000000 in
/-- **An accepted definition appends one global, holding no loan and no mark** (D169's three tests; the walk is
`runs_checkDef_tables`'s, `CheckItem.lean`). -/
theorem runs_checkDef_noLoan {d : Def} {st st' : MState} {b : Nat} (h : Runs (checkDef d) st b () st') :
    ∃ g, st'.globals = st.globals ++ [g] ∧ GNoLoan g := by
  have hET : ∀ (G : Tab) (f : Nat) (t : Term), GrowsIn G (Ochr.evalType f t) := fun G f => (machineGrows f).evalType
  have hEv : ∀ (G : Tab) (f : Nat) (typed : Bool) (t : Term) (hint given : Option Value),
      GrowsIn G (Ochr.eval f typed t hint given) :=
    fun G f => (machineGrows f).eval
  have hCv : ∀ (G : Tab) (f : Nat) (v w : Value), GrowsIn G (Ochr.conv f v w) := fun G f => (machineGrows f).conv
  have hBR : ∀ (G : Tab) (f : Nat) (what : String) (v T : Value) (lent : List Place) (lw : String),
      GrowsIn G (Ochr.bodyReturns f what v T lent lw) := fun G f => (machineGrows f).bodyReturns
  have hCF : ∀ (G : Tab) (f : Nat) (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat))
      (rd : List (DeclInfo × Value)), GrowsIn G (Ochr.checkFix f fv cs t capRec rd) := fun G f => (machineGrows f).checkFix
  unfold checkDef at h
  dsimp (config := { proj := false }) only at h
  obtain ⟨c, s₁, b₁, hd, h⟩ := Runs.bind_inv h
  obtain ⟨-, hs₁⟩ := runs_declared_inv hd
  subst hs₁
  clear hd
  cases c
  case true =>
    rw [if_pos rfl] at h
    obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
  rw [if_neg Bool.false_ne_true] at h
  by_cases hm : (d.cod :: d.doms).any (Term.mentionsConst d.name) = true
  · rw [if_pos hm] at h
    obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
  rw [if_neg hm] at h
  by_cases hr : (!((d.cod :: d.doms).all Term.refTopOk && d.body.refsOk)) = true
  · rw [if_pos hr] at h
    obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
  rw [if_neg hr] at h
  obtain ⟨_, s₂, b₂, hg₂, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
  obtain ⟨_, s₃, b₃, hg₃, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
  obtain ⟨_, s₄, b₄, hg₄, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
  have h₀ : TablesGrow s₁ s₄ := (hg₂.trans hg₃).trans hg₄
  clear hg₂ hg₃ hg₄
  by_cases he : d.doms.isEmpty = true
  · rw [if_pos he, runs_modify_bind] at h
    obtain ⟨_, s₅, b₅, hg₅, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₈, b₈, hg₈, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₉, b₉, hg₉, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₁₀, b₁₀, hg₁₀, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₁₁, b₁₁, hg₁₁, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨_, s₁₂, b₁₂, hg₁₂, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    obtain ⟨c, s₁₃, b₁₃, hg₁₃, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
    have hT : TablesGrow s₁ s₁₃ := by
      refine h₀.trans (TablesGrow.trans ?_ ((((((((hg₅.trans hg₆).trans hg₇).trans hg₈).trans hg₉).trans hg₁₀).trans
        hg₁₁).trans hg₁₂).trans hg₁₃))
      exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
    clear hg₅ hg₆ hg₇ hg₈ hg₉ hg₁₀ hg₁₁ hg₁₂ hg₁₃ h₀
    cases c
    all_goals first | rw [if_pos rfl] at h | rw [if_neg Bool.false_ne_true] at h
    all_goals
      -- D169's two tests (the type, the value) before the global is recorded
      rw [runs_pure_bind'] at h
      split at h
      · obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
      rename_i hty
      split at h
      · obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
      rename_i hval
      rw [runs_get_bind] at h
      obtain ⟨_, s₁₄, b₁₄, hg₁₄, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
      have hst := runs_modify_inv h
      subst hst
      refine ⟨_, by rw [hg₁₄.globals, hT.globals], ?_⟩
      exact ⟨value_noLoan_of_test hval, value_noLoan_of_test hty, fun _ hf => by cases hf⟩
  · rw [if_neg he] at h
    -- D169's test of the term, before anything is recorded (`by_cases`: `split` runs out of simp steps here)
    by_cases hfl : (Term.fix ⟨d.name⟩ d.hs d.doms d.cod d.dec d.body).hasLoanOrMark = true
    · rw [if_pos hfl] at h; obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
    rw [if_neg hfl] at h
    have hft := term_noLoan_of_test hfl
    -- main's D147: the global is appended before the check with `by`, after it without (in each branch of the model
    -- flag, which the `do` block's continuation is copied into)
    by_cases hi : d.implBy.isSome = true
    · rw [if_pos hi, runs_pure_bind'] at h
      have h₅ : TablesGrow s₁ s₄ := h₀
      clear h₀
      by_cases hds : d.dec.isSome = true
      · rw [if_pos hds, runs_modify_bind] at h
        have hn : ¬ d.dec.isNone = true := by
            intro hn'; cases e : d.dec with | none => (rw [e] at hds; cases hds) | some _ => (rw [e] at hn'; cases hn')
        obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₈, b₈, hg₈, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₉, b₉, hg₉, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        rw [if_neg hn] at h
        obtain ⟨_, rfl⟩ := runs_pure_inv h
        have hT := ((hg₆.trans hg₇).trans hg₈).trans hg₉
        refine ⟨_, by rw [hT.globals]; show s₄.globals ++ _ = _; rw [h₅.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl
      · rw [if_neg hds] at h
        have hn : d.dec.isNone = true := by
            cases e : d.dec with | none => rfl | some _ => (rw [e] at hds; exact absurd rfl hds)
        obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₈, b₈, hg₈, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        obtain ⟨_, s₉, b₉, hg₉, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
        rw [if_pos hn] at h
        have hst := runs_modify_inv h
        subst hst
        have hT := (((h₅.trans hg₆).trans hg₇).trans hg₈).trans hg₉
        refine ⟨_, by show s₉.globals ++ _ = _; rw [hT.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl
    · rw [if_neg hi] at h
      obtain ⟨model, s₅, b₅, hg₅, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
      have h₅ : TablesGrow s₁ s₅ := h₀.trans hg₅
      clear hg₅ h₀
      cases model
      · by_cases hds : d.dec.isSome = true
        · rw [if_pos hds, runs_modify_bind] at h
          have hn : ¬ d.dec.isNone = true := by
            intro hn'; cases e : d.dec with | none => (rw [e] at hds; cases hds) | some _ => (rw [e] at hn'; cases hn')
          simp only [hn, Bool.false_eq_true, if_false, ↓reduceIte] at h
          have hT := Runs.grows (growsM_of_growsIn fun G => by grows_goI) h
          refine ⟨_, by rw [hT.globals]; show s₅.globals ++ _ = _; rw [h₅.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl
        · rw [if_neg hds] at h
          have hn : d.dec.isNone = true := by
            cases e : d.dec with | none => rfl | some _ => (rw [e] at hds; exact absurd rfl hds)
          simp only [hn, Bool.false_eq_true, if_false, if_true, ↓reduceIte] at h
          obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          have hst := runs_modify_inv h
          subst hst
          have hT := (h₅.trans hg₆).trans hg₇
          refine ⟨_, by show s₇.globals ++ _ = _; rw [hT.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl
      · by_cases hds : d.dec.isSome = true
        · rw [if_pos hds, runs_modify_bind] at h
          have hn : ¬ d.dec.isNone = true := by
            intro hn'; cases e : d.dec with | none => (rw [e] at hds; cases hds) | some _ => (rw [e] at hn'; cases hn')
          obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₈, b₈, hg₈, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₉, b₉, hg₉, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          rw [if_neg hn] at h
          obtain ⟨_, rfl⟩ := runs_pure_inv h
          have hT := ((hg₆.trans hg₇).trans hg₈).trans hg₉
          refine ⟨_, by rw [hT.globals]; show s₅.globals ++ _ = _; rw [h₅.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl
        · rw [if_neg hds] at h
          have hn : d.dec.isNone = true := by
            cases e : d.dec with | none => rfl | some _ => (rw [e] at hds; exact absurd rfl hds)
          obtain ⟨_, s₆, b₆, hg₆, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₇, b₇, hg₇, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₈, b₈, hg₈, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          obtain ⟨_, s₉, b₉, hg₉, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
          rw [if_pos hn] at h
          have hst := runs_modify_inv h
          subst hst
          have hT := (((h₅.trans hg₆).trans hg₇).trans hg₈).trans hg₉
          refine ⟨_, by show s₉.globals ++ _ = _; rw [hT.globals], ?_⟩; exact fnG_noLoan hft rfl rfl rfl

/-- **`CheckDefRecordsClean`, proved** (was mc6's stand-in for D169). -/
theorem checkDefRecordsClean : CheckDefRecordsClean := by
  intro d st b st' h g hg hn
  obtain ⟨g0, he, hl⟩ := runs_checkDef_noLoan h
  rw [he, List.mem_append] at hg
  rcases hg with hg | hg
  · exact absurd hg hn
  · rw [List.mem_singleton] at hg; subst hg; exact hl

end Ochr.Meaning.Steps.Form.Master
