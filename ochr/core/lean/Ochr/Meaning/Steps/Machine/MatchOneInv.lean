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

/-- **The constructor-value path of `evalMatchInd`, at any number of constructors** (PROVED by unfolding; lead86): the
access, then a constructor value runs, after `scrutType` where typed, its arm by the tag, directly at one constructor
and inside `joinEnds` at several (`MatchOneInvD` and the several-constructor inversion are its cases); or, typed, the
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
        Runs (if d.ctors.length == 1 then
            (do Ochr.demand stS.wantHere; modify fun s => { s with tailNext := tail }
                Ochr.eval n typed a (if typed then none else E))
          else if tail then Ochr.joinDrop n (.matchInd p ty arms)
            (do Ochr.demand stS.wantHere; modify fun s => { s with tailNext := tail }
                Ochr.eval n typed a (if typed then none else E))
          -- merge1 (D183): not in tail position, the several-constructor match is its block's call
          else (do
            let ps ← if typed then (·.2) <$> Ochr.scrutType n p ty else pure []
            Ochr.blockCall n typed (.matchInd p ty arms) p
              (arms.zipIdx.map fun ((_, a'), c') => (Ochr.ctorRefinement n d ps c', a')) E))
          stS b₁ (v, T?) st') ∨
       (typed = true ∧ ∃ u : Value,
        ((∃ σ, u = .abs σ) ∨ (∃ t', u = .sealed t') ∨ (∃ l, u = .loan l)) ∧ ckContent stA.env p = some u ∧
        -- lead91 (job 2): at an unknown, the run after the access (`UnkEtaRun`)
        ∀ σ, u = .abs σ → UnkEtaRun n typed p ty arms E tail σ stA (v, T?) st')) := by
  -- MERGE(D183): the several-constructor non-tail branch is now the block's call
  sorry

/-- **`MatchOneInvD`, PROVED** (`matchValInv_gen` at one constructor; RULING-86-1). -/
theorem matchOneInvD : Master.MatchOneInvD := by
  intro n typed p ty arms E tail st st' b v T? hone hdir hbt h
  obtain ⟨d, stA, bA, hfind, hsort, hacc, hcases⟩ := matchValInv_gen hdir hbt h
  have hlen := hone d hfind
  refine ⟨d, stA, bA, hfind, hsort, hlen, hacc, ?_⟩
  rcases hcases with ⟨c, hh, ps, fs, stS, h', a, bS, b₁, hu, hsc, hun, hca, -, hget, hr⟩ | h2
  · simp only [hlen, BEq.rfl, if_true] at hr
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
    ∃ b, Runs (Ochr.evalMatchInd m typed p ty arms (if typed then none else if st.curTail then hint else none)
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
