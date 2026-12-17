import Ochr.Meaning.Steps.Machine.PlaceInv
import Ochr.Meaning.Steps.MasterMatchOne
import Ochr.Meaning.Steps.MovedPlace

/-!
# `MatchOneInvD` by unfolding (lead86, RULING-86-1; rule 3, attempted before believing)

`evalMatchInd (n + 1)` at a direct scrutinee: `projIn` finds no field step and writes nothing (`runs_projIn_direct`);
`abstractMatchCheck` and `byTypeMatch` only read (a success leaves the state, the budget and the log as they were:
`rml_abstractMatchCheck`, `rml_byTypeMatch`), so the access the statement names (`abstractMatchCheck`, `accessPath`,
`accessNeutralHead`) is a run of its own from the entry state; then the content: a constructor value runs its one arm
(the declaration read again by `lookupInd` is the entry's, the tables only growing: `TablesGrow.inds`), an unknown or a
neutral is stuck untyped, anything else is an error.
-/

namespace Ochr.Meaning.Steps.Machine

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- A run of an `if` is a run of the branch its condition takes. -/
theorem ite_inv {α : Type} {c : Prop} [Decidable c] {x y : M α} {s s' : MState} {b : Nat} {a : α}
    (h : Runs (if c then x else y) s b a s') : (c ∧ Runs x s b a s') ∨ (¬ c ∧ Runs y s b a s') := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact .inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact .inr ⟨hc, h⟩

private theorem throw_false {α : Type} {e : Fail} {a : α} {st st' : MState} {b : Nat}
    (h : Runs (throw e : M α) st b a st') : False := by
  obtain ⟨L, left, log, h⟩ := h
  cases h

/-- `lookupInd` only reads. -/
theorem rml_lookupInd {n : String} {st st₁ : MState} {b b₁ : Nat} {L L₁ : Array LogEntry} {d : IndDecl}
    (h : runMachineL (Ochr.lookupInd n) st b L = (.ok d st₁, b₁, L₁)) :
    st₁ = st ∧ b₁ = b ∧ L₁ = L ∧ st.inds.find? (·.name == n) = some d := by
  unfold Ochr.lookupInd at h
  rw [runMachineL_bind, runMachineL_get] at h
  simp only at h
  split at h
  · rename_i d' hd
    rw [runMachineL_pure] at h
    simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hd⟩
  · rw [runMachineL_err] at h; cases h

/-- `byTypeMatch` only reads. -/
theorem rml_byTypeMatch {ty : String} {arms : List (Hint × Term)} {st st₁ : MState} {b b₁ : Nat}
    {L L₁ : Array LogEntry} {r : Bool}
    (h : runMachineL (Ochr.byTypeMatch ty arms) st b L = (.ok r st₁, b₁, L₁)) : st₁ = st ∧ b₁ = b ∧ L₁ = L := by
  unfold Ochr.byTypeMatch at h
  split at h
  · rw [runMachineL_pure] at h
    simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
    exact ⟨h.1.2.symm, h.2.1.symm, h.2.2.symm⟩
  · rw [runMachineL_bind] at h
    rcases e : runMachineL (Ochr.lookupInd ty) st b L with ⟨o, b₂, L₂⟩
    rw [e] at h
    rcases o with ⟨d, s₂⟩ | f | m
    · obtain ⟨rfl, rfl, rfl, -⟩ := rml_lookupInd e
      simp only [runMachineL_pure, Prod.mk.injEq, Outcome.ok.injEq] at h
      exact ⟨h.1.2.symm, h.2.1.symm, h.2.2.symm⟩
    · cases h
    · cases h

/-- `abstractMatchCheck` only reads (K3's test: the declaration and the runtime flags, an error otherwise). -/
theorem rml_abstractMatchCheck {p : Place} {ty : String} {st st₁ : MState} {b b₁ : Nat} {L L₁ : Array LogEntry}
    {u : Unit} (h : runMachineL (Ochr.abstractMatchCheck p ty) st b L = (.ok u st₁, b₁, L₁)) :
    st₁ = st ∧ b₁ = b ∧ L₁ = L := by
  unfold Ochr.abstractMatchCheck at h
  split at h
  · rw [runMachineL_pure] at h
    simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
    exact ⟨h.1.2.symm, h.2.1.symm, h.2.2.symm⟩
  · rw [runMachineL_bind] at h
    rcases e : runMachineL (Ochr.lookupInd ty) st b L with ⟨o, b₂, L₂⟩
    rw [e] at h
    rcases o with ⟨d, s₂⟩ | f | m
    · obtain ⟨rfl, rfl, rfl, -⟩ := rml_lookupInd e
      simp only [Ochr.atRuntime, runMachineL_bind, runMachineL_get, runMachineL_pure] at h
      split at h
      · rw [runMachineL_bind] at h
        split at h
        · rw [runMachineL_err] at h; cases h
        · cases h
        · cases h
      · rw [runMachineL_pure] at h
        simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
        exact ⟨h.1.2.symm, h.2.1.symm, h.2.2.symm⟩
    · cases h
    · cases h

/-- `byTypeMatch` answering `false` read a declaration of the name that is not a proposition. -/
theorem rml_byTypeMatch_false {ty : String} {arms : List (Hint × Term)} {st st₁ : MState} {b b₁ : Nat}
    {L L₁ : Array LogEntry}
    (h : runMachineL (Ochr.byTypeMatch ty arms) st b L = (.ok false st₁, b₁, L₁)) :
    ∃ d, st.inds.find? (·.name == ty) = some d ∧ d.sort ≠ 0 := by
  unfold Ochr.byTypeMatch at h
  split at h
  · rw [runMachineL_pure] at h
    simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
    exact absurd h.1.1 (by decide)
  · rw [runMachineL_bind] at h
    rcases e : runMachineL (Ochr.lookupInd ty) st b L with ⟨o, b₂, L₂⟩
    rw [e] at h
    rcases o with ⟨d, s₂⟩ | f | m
    · obtain ⟨-, -, -, hd⟩ := rml_lookupInd e
      simp only [runMachineL_pure, Prod.mk.injEq, Outcome.ok.injEq] at h
      exact ⟨d, hd, fun e0 => by simp [e0] at h⟩
    · cases h
    · cases h

/-- `ctorArms` (D146) only reads: it hands back the arms themselves, one per constructor. -/
theorem runs_ctorArms_inv {d : IndDecl} {p : Place} {arms carms : List (Hint × Term)} {st st' : MState} {b : Nat}
    (h : Runs (Ochr.ctorArms d p arms) st b carms st') : carms = arms ∧ st' = st ∧ arms.length = d.ctors.length := by
  unfold Ochr.ctorArms at h
  simp only at h
  rcases ite_inv h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, _, _, -, h⟩ := Runs.bind_inv h
    exact (runs_err_bind_false h).elim
  · rcases ite_inv h with ⟨hc, h⟩ | ⟨-, h⟩
    · obtain ⟨rfl, rfl⟩ := runs_pure_inv h
      exact ⟨rfl, rfl, by simpa using hc⟩
    · obtain ⟨_, _, _, -, h⟩ := Runs.bind_inv h
      exact (runs_err_bind_false h).elim

/-- `matchContent` reads the place's content, `⊥` an error. -/
theorem runs_matchContent_inv {p : Place} {st st' : MState} {b : Nat} {v : Value}
    (h : Runs (Ochr.matchContent p) st b v st') : st' = st ∧ ckContent st.env p = some v := by
  unfold Ochr.matchContent at h
  obtain ⟨w, s₁, b₁, hc, h₁⟩ := Runs.bind_inv h
  obtain ⟨rfl, hw⟩ := runs_content_inv hc
  split at h₁
  · obtain ⟨_, _, _, -, h₂⟩ := Runs.bind_inv h₁
    exact (runs_err_false h₂).elim
  · obtain ⟨rfl, rfl⟩ := runs_pure_inv h₁
    exact ⟨rfl, hw⟩

/-- **`evalMatchInd`'s lines after the access at an UNKNOWN, in a typed run** (lead91, job 2; RULING-91-3): `scrutType`
(the declaration `dS` it RETURNS: the uniform form), `ctorArms` (the arms as they are), then at one constructor of `dS` the
η in place (`etaInPlace`), the hint substituted (`E.mapM substV`), and the match re-entered one fuel down; at several,
the split closed off (its run not exposed here: the stuck block, parked). -/
def UnkEtaRun (n : Nat) (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (E : Option Value)
    (tail : Bool) (σ : Nat) (stA : MState) (out : Value × Option Value) (st' : MState) : Prop :=
  ∃ (dS : IndDecl) (ps : List Value) (stS : MState) (bS : Nat), Runs (Ochr.scrutType n p ty) stA bS (dS, ps) stS ∧
    arms.length = dS.ctors.length ∧
    ((dS.ctors.length = 1 ∧ ∃ (r : Value) (stE stF : MState) (bE bM bR : Nat) (E' : Option Value),
        Runs (Ochr.etaInPlace n σ dS ps) stS bE r stE ∧ Runs (E.mapM (Ochr.substV n (.abs σ) r)) stE bM E' stF ∧
        Runs (Ochr.evalMatchInd n typed p ty arms E' tail) stF bR out st') ∨
     dS.ctors.length ≠ 1)

/-- **The constructor-value path of `evalMatchInd`** (PROVED by unfolding; lead86; restated by merge1 at D183): the
access, then a constructor value: after `scrutType` where typed, the arm of the tag, run directly at one constructor
(`MatchOneInvD` is this case); at several the match is no longer exposed here (`matchValInv_sev`, below); or, typed, the
content after the access is an unknown or a neutral. -/
theorem matchValInv_gen {n : Nat} {typed : Bool} {p : Place} {ty : String} {arms : List (Hint × Term)}
    {E : Option Value} {tail : Bool} {st st' : MState} {b : Nat} {v : Value} {T? : Option Value} (hdir : p.Direct)
    (hbt : ∀ b' st₁ r, Runs (Ochr.byTypeMatch ty arms) st b' r st₁ → r = false)
    (h : Runs (Ochr.evalMatchInd (n + 1) typed p ty arms E tail) st b (v, T?) st') :
    ∃ (d : IndDecl) (stA : MState) (bA : Nat),
      st.inds.find? (·.name == ty) = some d ∧ d.sort ≠ 0 ∧
      Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath n p; Ochr.accessNeutralHead n p) st bA () stA ∧
      ((∃ (c : Nat) (hh : Hint) (ps fs : List Value) (stS : MState) (h' : Hint) (a : Term) (bS b₁ : Nat),
        ckContent stA.env p = some (.ind ty c hh ps fs) ∧
        (typed = true → ∃ dps, Runs (Ochr.scrutType n p ty) stA bS dps stS) ∧ (typed = false → stS = stA) ∧
        (∃ bC, Runs (Ochr.ctorArms d p arms) stS bC arms stS) ∧ arms.length = d.ctors.length ∧
        arms[c]? = some (h', a) ∧
        -- merge1 (D183): at ONE constructor the arm runs directly (unchanged); at several the match is `joinDrop`'s in
        -- tail position, else its block's call (`matchValInv_sev`, separate)
        (d.ctors.length = 1 →
          Runs (do Ochr.demand stS.wantHere; modify fun s => { s with tailNext := tail }
                   Ochr.eval n typed a (if typed || !tail then none else E))
            stS b₁ (v, T?) st') ∧
        -- lead107: at several constructors IN TAIL POSITION the same arm inside `joinDrop` (D84; `matchValInv_sevTail`)
        (d.ctors.length ≠ 1 → tail = true →
          Runs (Ochr.joinDrop n (.matchInd p ty arms)
                 (do Ochr.demand stS.wantHere; modify fun s => { s with tailNext := tail }
                     Ochr.eval n typed a (if typed || !tail then none else E)))
            stS b₁ (v, T?) st')) ∨
       (typed = true ∧ ∃ u : Value,
        ((∃ σ, u = .abs σ) ∨ (∃ t', u = .sealed t') ∨ (∃ l, u = .loan l)) ∧ ckContent stA.env p = some u ∧
        -- lead91 (job 2): at an unknown, the run after the access (`UnkEtaRun`)
        ∀ σ, u = .abs σ → UnkEtaRun n typed p ty arms E tail σ stA (v, T?) st')) := by
  unfold Ochr.evalMatchInd at h
  obtain ⟨o, s₁, b₁, hp, h₁⟩ := Runs.bind_inv h
  clear h
  obtain ⟨rfl, hs₁⟩ := runs_projIn_direct hdir hp
  subst hs₁
  obtain ⟨L, left, log, h₂⟩ := h₁
  simp only at h₂
  rw [runMachineL_bind] at h₂
  rcases e₂ : runMachineL (Ochr.abstractMatchCheck p ty) s₁ b₁ L with ⟨o₂, b₂, L₂⟩
  rw [e₂] at h₂
  rcases o₂ with ⟨u₂, s₂⟩ | _ | _
  rotate_left
  · cases h₂
  · cases h₂
  obtain ⟨hs₂, hb₂, hL₂⟩ := rml_abstractMatchCheck e₂
  subst hs₂ hb₂ hL₂
  dsimp only at h₂
  rw [runMachineL_bind] at h₂
  rcases e₃ : runMachineL (Ochr.byTypeMatch ty arms) s₂ b₂ L₂ with ⟨o₃, b₃, L₃⟩
  rw [e₃] at h₂
  rcases o₃ with ⟨bt, s₃⟩ | _ | _
  rotate_left
  · cases h₂
  · cases h₂
  obtain ⟨hs₃, hb₃, hL₃⟩ := rml_byTypeMatch e₃
  subst hs₃ hb₃ hL₃
  have hbt' : bt = false := hbt b₃ s₃ bt ⟨L₃, b₃, L₃, e₃⟩
  subst hbt'
  obtain ⟨d, hfind, hsort⟩ := rml_byTypeMatch_false e₃
  dsimp only at h₂
  simp only [Bool.false_eq_true, if_false] at h₂
  rw [runMachineL_bind] at h₂
  rcases e₄ : runMachineL (Ochr.accessPath n p) s₃ b₃ L₃ with ⟨o₄, b₄, L₄⟩
  rw [e₄] at h₂
  rcases o₄ with ⟨u₄, s₄⟩ | _ | _
  rotate_left
  · cases h₂
  · cases h₂
  dsimp only at h₂
  rw [runMachineL_bind] at h₂
  rcases e₅ : runMachineL (Ochr.accessNeutralHead n p) s₄ b₄ L₄ with ⟨o₅, b₅, L₅⟩
  rw [e₅] at h₂
  rcases o₅ with ⟨u₅, stA⟩ | _ | _
  rotate_left
  · cases h₂
  · cases h₂
  dsimp only at h₂
  have hacc : Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath n p; Ochr.accessNeutralHead n p) s₃ b₃ () stA :=
    ⟨L₃, b₅, L₅, by simp only [runMachineL_bind, e₂, e₄, e₅]⟩
  have hgA : TablesGrow s₃ stA :=
    (Steps.grows_accessPath n p s₃ b₃ u₄ s₄ ⟨L₃, b₄, L₄, e₄⟩).trans
      (growsM_of_growsIn (fun _ => (machineGrows n).accessNeutralHead p) s₄ b₄ u₅ stA ⟨L₄, b₅, L₅, e₅⟩)
  have h₃ : Runs _ stA b₅ (v, T?) st' := ⟨L₅, left, log, h₂⟩
  clear h₂
  obtain ⟨u, s₆, b₆, hmc, h₄⟩ := Runs.bind_inv h₃
  clear h₃
  obtain ⟨hs₆, hu⟩ := runs_matchContent_inv hmc
  subst s₆
  refine ⟨d, stA, b₃, hfind, hsort, hacc, ?_⟩
  have hdA : stA.inds.find? (·.name == ty) = some d := by rw [hgA.inds]; exact hfind
  split at h₄
  · -- a constructor value: its one arm
    rename_i t c hh ps fs
    rcases ite_inv h₄ with ⟨-, h₅⟩ | ⟨htt, h₅⟩
    · obtain ⟨_, _, _, -, h₆⟩ := Runs.bind_inv h₅
      exact (runs_err_bind_false h₆).elim
    have hty : t = ty := by simpa using htt
    subst t
    -- the arm, from the state after `scrutType` (typed) or the access's end (untyped)
    rcases ite_inv h₅ with ⟨htyp, h₆⟩ | ⟨htyp, h₆⟩
    · obtain ⟨_, stS, b₇, hsc₀, h₇⟩ := Runs.bind_inv h₆
      obtain ⟨dps, hsc₁⟩ := runs_discard_inv hsc₀
      have hgS : TablesGrow stA stS :=
        growsM_of_growsIn (fun _ => (machineGrows n).scrutType p ty) stA _ dps stS hsc₁
      have hdS : stS.inds.find? (·.name == ty) = some d := by rw [hgS.inds]; exact hdA
      have hsc : typed = true → ∃ dps, Runs (Ochr.scrutType n p ty) stA b₆ dps stS := fun _ => ⟨dps, hsc₁⟩
      have hun : typed = false → stS = stA := fun e => by simp [e] at htyp
      generalize b₆ = bS at hsc
      obtain ⟨d', s₈, b₈, hlk, h₈⟩ := Runs.bind_inv h₇
      obtain ⟨hs₈, hd'⟩ := Steps.runs_lookupInd_inv hlk
      subst s₈
      have hdd : d' = d := Option.some.inj (hd'.symm.trans hdS)
      subst d'
      obtain ⟨carms, s₉, b₉, hca, h₉⟩ := Runs.bind_inv h₈
      have hca' := hca
      obtain ⟨hcarms, hs₉, hlA⟩ := runs_ctorArms_inv hca
      subst s₉
      split at h₉
      · rename_i h' a hget
        obtain ⟨w, s₁₀, b₁₀, hw, h₁₀⟩ := Runs.bind_inv h₉
        obtain ⟨hw', hs₁₀⟩ := runs_wanted_inv hw
        subst s₁₀ hw'
        subst hcarms
        exact .inl ⟨c, hh, ps, fs, stS, h', a, bS, b₁₀, hu, hsc, hun, ⟨b₈, hca'⟩, hlA, hget, fun hl => by
          simp only [hl, BEq.rfl, if_true] at h₁₀; exact h₁₀, fun hl ht => by
          subst ht
          simp only [show (d.ctors.length == 1) = false from by simpa using hl, Bool.false_eq_true, ↓reduceIte] at h₁₀
          exact h₁₀⟩
      · exact (runs_err_false h₉).elim
    · have hdS := hdA
      have hsc : typed = true → ∃ dps, Runs (Ochr.scrutType n p ty) stA 0 dps stA := fun e => absurd e htyp
      have hun : typed = false → stA = stA := fun _ => rfl
      generalize (0 : Nat) = bS at hsc
      have h₇ := h₆
      obtain ⟨d', s₈, b₈, hlk, h₈⟩ := Runs.bind_inv h₇
      obtain ⟨hs₈, hd'⟩ := Steps.runs_lookupInd_inv hlk
      subst s₈
      have hdd : d' = d := Option.some.inj (hd'.symm.trans hdS)
      subst d'
      obtain ⟨carms, s₉, b₉, hca, h₉⟩ := Runs.bind_inv h₈
      have hca' := hca
      obtain ⟨hcarms, hs₉, hlA⟩ := runs_ctorArms_inv hca
      subst s₉
      split at h₉
      · rename_i h' a hget
        obtain ⟨w, s₁₀, b₁₀, hw, h₁₀⟩ := Runs.bind_inv h₉
        obtain ⟨hw', hs₁₀⟩ := runs_wanted_inv hw
        subst s₁₀ hw'
        subst hcarms
        exact .inl ⟨c, hh, ps, fs, stA, h', a, bS, b₁₀, hu, hsc, hun, ⟨b₈, hca'⟩, hlA, hget, fun hl => by
          simp only [hl, BEq.rfl, if_true] at h₁₀; exact h₁₀, fun hl ht => by
          subst ht
          simp only [show (d.ctors.length == 1) = false from by simpa using hl, Bool.false_eq_true, ↓reduceIte] at h₁₀
          exact h₁₀⟩
      · exact (runs_err_false h₉).elim
  · obtain ⟨_, _, _, -, h₅⟩ := Runs.bind_inv h₄
    exact (runs_err_false h₅).elim
  · rename_i σ
    rcases ite_inv h₄ with ⟨-, h₅⟩ | ⟨htt, h₅⟩
    · unfold Ochr.stuckOn at h₅; exact (throw_false h₅).elim
    · refine .inr ⟨by simpa using htt, _, .inl ⟨σ, rfl⟩, hu, fun σ' e => ?_⟩
      cases e
      obtain ⟨⟨dS, ps⟩, stS, bS, hsc, h₆⟩ := Runs.bind_inv h₅
      obtain ⟨carms, s₇, b₇, hca, h₇⟩ := Runs.bind_inv h₆
      obtain ⟨rfl, rfl, hlA⟩ := runs_ctorArms_inv hca
      refine ⟨dS, ps, s₇, b₆, hsc, hlA, ?_⟩
      by_cases hl : dS.ctors.length = 1
      · refine .inl ⟨hl, ?_⟩
        rcases ite_inv h₇ with ⟨-, h₈⟩ | ⟨hne, -⟩
        · obtain ⟨r, stE, bE', heta, h₉⟩ := Runs.bind_inv h₈
          obtain ⟨u', stE', bF, hfire, h₁₀⟩ := Runs.bind_inv h₉
          obtain rfl := Steps.runs_fire_inv hfire
          obtain ⟨E', stF, bM, hmap, h₁₁⟩ := Runs.bind_inv h₁₀
          exact ⟨r, _, stF, b₇, bF, bM, E', heta, hmap, h₁₁⟩
        · exact absurd (by simpa using hl) hne
      · exact .inr hl
  · rename_i t'
    rcases ite_inv h₄ with ⟨-, h₅⟩ | ⟨htt, -⟩
    · unfold Ochr.stuckOn at h₅; exact (throw_false h₅).elim
    · exact .inr ⟨by simpa using htt, _, .inr (.inl ⟨t', rfl⟩), hu, fun σ e => by cases e⟩
  · rename_i l
    rcases ite_inv h₄ with ⟨-, h₅⟩ | ⟨htt, -⟩
    · unfold Ochr.stuckOn at h₅; exact (throw_false h₅).elim
    · exact .inr ⟨by simpa using htt, _, .inr (.inr ⟨l, rfl⟩), hu, fun σ e => by cases e⟩
  · exact (runs_err_false h₄).elim

/-- **The constructor-value path at SEVERAL constructors IN TAIL POSITION, untyped** (lead107; PROVED, a projection of
`matchValInv_gen`, whose walk of `evalMatchInd` covers the `else if tail` branch): the access, a constructor value of the
tag `c`, the arm `arms[c]` run inside `joinDrop` (D84: the join's drops after it) from the access's end, handed the
match's own hint (`E`; untyped, at tail). The tail half of the stub `matchValInv_sev` stood for (below). -/
theorem matchValInv_sevTail {n : Nat} {p : Place} {ty : String} {arms : List (Hint × Term)} {E : Option Value}
    {st st' : MState} {b : Nat} {v : Value} {T? : Option Value} (hdir : p.Direct)
    (hbt : ∀ b' st₁ r, Runs (Ochr.byTypeMatch ty arms) st b' r st₁ → r = false)
    (h : Runs (Ochr.evalMatchInd (n + 1) false p ty arms E true) st b (v, T?) st') :
    ∃ (d : IndDecl) (stA : MState) (bA c : Nat) (hh : Hint) (ps fs : List Value) (h' : Hint) (a : Term) (b₁ : Nat),
      st.inds.find? (·.name == ty) = some d ∧ d.sort ≠ 0 ∧
      Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath n p; Ochr.accessNeutralHead n p) st bA () stA ∧
      ckContent stA.env p = some (.ind ty c hh ps fs) ∧ arms.length = d.ctors.length ∧ arms[c]? = some (h', a) ∧
      (d.ctors.length ≠ 1 →
        Runs (Ochr.joinDrop n (.matchInd p ty arms)
               (do Ochr.demand stA.wantHere; modify fun s => { s with tailNext := true }; Ochr.eval n false a E))
          stA b₁ (v, T?) st') := by
  obtain ⟨d, stA, bA, hfind, hsort, hacc, hcases⟩ := matchValInv_gen hdir hbt h
  rcases hcases with ⟨c, hh, ps, fs, stS, h', a, bS, b₁, hu, -, hun, -, hlA, hget, -, hr⟩ | ⟨htyp, -⟩
  · obtain rfl := hun rfl
    exact ⟨d, _, bA, c, hh, ps, fs, h', a, b₁, hfind, hsort, hacc, hu, hlA, hget, fun hl => hr hl rfl⟩
  · cases htyp

/-- **The constructor-value path at SEVERAL constructors OUT OF tail position** (merge1; STATED, not proved; lead107:
the tail half split off as `matchValInv_sevTail`, PROVED, above): (D183) the match is its block's call, `scrutType`'s
parameters where typed, every arm with its constructor's refinement. No consumer. merge2 (D187): `blockCall` no longer
takes the scrutinee place. CAUTION (lead107): as stated `stS`, `b₁` are universally quantified, which no inversion can
give (the run's state after the access is determined by the run): a consumer needs them existential, as in
`matchValInv_sevTail`. -/
theorem matchValInv_sev {n : Nat} {typed : Bool} {p : Place} {ty : String} {arms : List (Hint × Term)}
    {E : Option Value} {st st' : MState} {b : Nat} {v : Value} {T? : Option Value} {d : IndDecl}
    {stS : MState} {b₁ : Nat} (hdir : p.Direct) (hfind : st.inds.find? (·.name == ty) = some d)
    (hsev : d.ctors.length ≠ 1)
    (h : Runs (Ochr.evalMatchInd (n + 1) typed p ty arms E false) st b (v, T?) st') :
    Runs (do
            let ps ← if typed then (·.2) <$> Ochr.scrutType n p ty else pure []
            Ochr.blockCall n typed (.matchInd p ty arms)
              (arms.zipIdx.map fun ((_, a'), c') => (Ochr.ctorRefinement n d ps c', a')) E)
      stS b₁ (v, T?) st' := by
  -- MERGE(D183/D187): the block's design is still moving
  sorry

/-- **`MatchOneInvD`, PROVED** (`matchValInv_gen` at one constructor; RULING-86-1). -/
theorem matchOneInvD : Master.MatchOneInvD := by
  intro n typed p ty arms E tail st st' b v T? hone hdir hbt h
  obtain ⟨d, stA, bA, hfind, hsort, hacc, hcases⟩ := matchValInv_gen hdir hbt h
  have hlen := hone d hfind
  refine ⟨d, stA, bA, hfind, hsort, hlen, hacc, ?_⟩
  rcases hcases with ⟨c, hh, ps, fs, stS, h', a, bS, b₁, hu, hsc, hun, hca, -, hget, hr, -⟩ | h2
  · replace hr := hr hlen
    unfold Ochr.demand at hr
    rw [runs_modify_bind, runs_modify_bind] at hr
    exact .inl ⟨c, hh, ps, fs, stS, arms, h', a, bS, b₁, hu, hsc, hun, hca, hget, hr⟩
  · obtain ⟨ht, u, hu, hcu, -⟩ := h2
    exact .inr ⟨ht, u, hu, hcu⟩

/-- `byTypeMatch` only reads (a `Runs` form). -/
theorem runs_byTypeMatch_state {ty : String} {arms : List (Hint × Term)} {st st₁ : MState} {b : Nat} {r : Bool}
    (h : Runs (Ochr.byTypeMatch ty arms) st b r st₁) : st₁ = st := by
  obtain ⟨L, left, log, h⟩ := h
  exact (rml_byTypeMatch h).1

/-- **`evalCore`'s `.matchInd` clause, as the run of `evalMatchInd` from the entry state** (CHECKER, PROVED): `tick`
touches only the budget, the tail flag and `wanted` only read, the match is no place operand; the expected type handed
the match is, untyped, the hint in tail position and none otherwise (D124), typed, none unless the match is by type. -/
theorem runs_evalCore_matchInd {m : Nat} {typed : Bool} {p : Place} {ty : String} {arms : List (Hint × Term)}
    {hint given : Option Value} {st st' : MState} {bh : Nat} {r : Value × Option Value}
    (hnb : ∀ b' st₁ x, Runs (Ochr.byTypeMatch ty arms) st b' x st₁ → x = false)
    (h : Runs (Ochr.evalCore (m + 1) typed (.matchInd p ty arms) hint given) st bh r st') :
    -- merge2 (D188): untyped, the match is handed its hint at every tail flag (its one arm takes it only at tail, below)
    ∃ b, Runs (Ochr.evalMatchInd m typed p ty arms (if typed then none else hint)
      st.curTail) st b r st' := by
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h₁⟩ := Runs.tick_bind h
  clear h
  obtain ⟨want, s₁, b₂, hw, h₂⟩ := Runs.bind_inv (runs_get_bind.mp h₁)
  clear h₁
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1 hw2
  simp only [Term.placeOperand?] at h₂
  cases typed with
  | true =>
    simp only [if_true] at h₂ ⊢
    obtain ⟨E, s₂, b₃, hE, h₃⟩ := Runs.bind_inv h₂
    obtain ⟨x, s₄, b₄, hx, hE'⟩ := Runs.bind_inv hE
    have hs₄ := runs_byTypeMatch_state hx
    subst hs₄
    have hx' := hnb _ _ _ hx
    subst hx'
    simp only [Bool.false_eq_true, if_false] at hE'
    obtain ⟨rfl, rfl⟩ := runs_pure_inv hE'
    exact ⟨b₃, h₃⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h₂ ⊢
    obtain ⟨E, s₂, b₃, hE, h₃⟩ := Runs.bind_inv h₂
    obtain ⟨rfl, rfl⟩ := runs_pure_inv hE
    exact ⟨b₃, h₃⟩

end Ochr.Meaning.Steps.Machine
