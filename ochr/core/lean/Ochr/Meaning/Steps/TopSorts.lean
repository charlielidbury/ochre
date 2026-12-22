import Ochr.Meaning.Steps.Machine.CheckIndSpec
import Ochr.Meaning.Steps.Machine.CheckItem
import Ochr.Meaning.Steps.TopConst

/-!
# The top's restriction `SortsG`, PROVED (lead44, 2026-11-28; docs/31 D256 on)

`Top.SortsG` (no data declaration of the program at `Type₁`) was a named hypothesis of `consistency_of_master`, read
true. It is a fact about the checker alone, at every list of items and every fuel: `checkInd` rejects a sort above
`Type₀` ("an inductive type is in Prop or Type") before it writes anything, and only an accepted inductive
declaration adds to the declarations (`checkItem_tables`). So the hypothesis is discharged
(`Top.sortsG_indsOf`). What lifting the restriction would need is the model's, not the checker's: docs/31 D256.
-/

namespace Ochr.Meaning.Steps.Machine
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form

set_option maxHeartbeats 8000000 in
/-- **An accepted inductive declaration is in `Prop` or `Type₀`**: `checkInd`'s third test. -/
theorem runs_checkInd_sort {d : IndDecl} {st st' : MState} {b : Nat} (h : Runs (checkInd d) st b () st') :
    d.sort ≤ 1 := by
  unfold checkInd at h
  dsimp (config := { proj := false }) only at h
  obtain ⟨c, s₁, b₁, hd, h⟩ := Runs.bind_inv h
  obtain ⟨_, hs₁⟩ := runs_declared_inv hd
  subst hs₁
  clear hd
  cases c
  case true =>
    rw [if_pos rfl] at h
    obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
  rw [if_neg Bool.false_ne_true] at h
  obtain ⟨_, s₂, b₂, _, h⟩ := Runs.grows_bind (fun G => by grows_goI) h
  by_cases hsort : d.sort > 1
  · rw [if_pos hsort] at h
    obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact (runs_err_false he).elim
  omega

/-- Along the items, every declaration added is in `Prop` or `Type₀`. -/
theorem sigAfterFrom_sorts (cfg : Config) (fuel : Nat) :
    ∀ (items : List Item) (start : List GDef × List IndDecl), (∀ d ∈ start.2, d.sort ≠ 2) →
      ∀ d ∈ (sigAfterFrom cfg fuel start items).2, d.sort ≠ 2
  | [], _, h => h
  | it :: items, start, h => by
    unfold sigAfterFrom
    rw [List.foldl_cons]
    apply sigAfterFrom_sorts cfg fuel items
    split
    · rename_i st' hst
      obtain ⟨hI, hD⟩ := checkItem_tables it _ st' fuel hst
      cases it with
      | ind d =>
        rw [(hI d rfl).1]
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he
          subst he
          have hr := runs_of_runMachine_fst hst
          unfold checkItem at hr
          obtain ⟨_, s₁, b₁, _, h₂⟩ := Runs.bind_inv hr
          have := runs_checkInd_sort h₂
          show d.sort ≠ 2
          omega
      | defn d => rw [(hD d rfl).1]; exact h
    · exact h

/-- **`CheckIndNoRefG`, PROVED** (lead88, RULING-88-3, by unfolding through `runs_checkInd_fields`): an accepted
`checkInd` adds a declaration with no field declared a borrow type. `checkInd` tests every field's term with
`firstOrderTerm` (D36, "fields are first-order data": its pure mirror `foB` is `false` at `&A`) before its evaluated
type with `typeHasRef` ("no borrows inside data", `Check.lean`); the first already refuses `&A`. What `CtxS.noRefField`
asks of each declaration of the state. -/
theorem runs_checkInd_noRef {d : IndDecl} {st st' : MState} {b : Nat} (h : Runs (checkInd d) st b () st') :
    ∀ c j, fieldTermRef d c j = false := by
  intro c j
  have hF := runs_checkInd_fields h
  unfold fieldTermRef
  cases hFT : fieldTerm d c j with
  | none => rfl
  | some FT =>
    cases FT with
    | ref A =>
      exfalso
      unfold fieldTerm at hFT
      obtain ⟨⟨fname, FT'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hFT
      obtain ⟨⟨cn, fields⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
      simp only at h2
      subst h2
      have := (hF c cn fields h3 j fname _ h4).1
      simp [DataModel.Exists.Knot.foB] at this
    | _ => rfl

set_option maxHeartbeats 8000000 in
/-- Along the items, no declaration added has a field declared a borrow type. -/
theorem sigAfterFrom_noRef (cfg : Config) (fuel : Nat) :
    ∀ (items : List Item) (start : List GDef × List IndDecl), (∀ d ∈ start.2, ∀ c j, fieldTermRef d c j = false) →
      ∀ d ∈ (sigAfterFrom cfg fuel start items).2, ∀ c j, fieldTermRef d c j = false
  | [], _, h => h
  | it :: items, start, h => by
    unfold sigAfterFrom
    rw [List.foldl_cons]
    apply sigAfterFrom_noRef cfg fuel items
    split
    · rename_i st' hst
      obtain ⟨hI, hD⟩ := checkItem_tables it _ st' fuel hst
      cases it with
      | ind d =>
        rw [(hI d rfl).1]
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he
          subst he
          have hr := runs_of_runMachine_fst hst
          unfold checkItem at hr
          obtain ⟨_, s₁, b₁, _, h₂⟩ := Runs.bind_inv hr
          intro c j
          exact runs_checkInd_noRef h₂ c j
      | defn d => rw [(hD d rfl).1]; exact h
    · exact h

set_option maxHeartbeats 8000000 in
/-- Along the items, every declaration added is in `Prop` or `Type₀` (`d.sort ≤ 1`; lead161, for `CtxS.sortLe`): as
`sigAfterFrom_noRef`, from `checkInd`'s test (`runs_checkInd_sort`). -/
theorem sigAfterFrom_sortLe (cfg : Config) (fuel : Nat) :
    ∀ (items : List Item) (start : List GDef × List IndDecl), (∀ d ∈ start.2, d.sort ≤ 1) →
      ∀ d ∈ (sigAfterFrom cfg fuel start items).2, d.sort ≤ 1
  | [], _, h => h
  | it :: items, start, h => by
    unfold sigAfterFrom
    rw [List.foldl_cons]
    apply sigAfterFrom_sortLe cfg fuel items
    split
    · rename_i st' hst
      obtain ⟨hI, hD⟩ := checkItem_tables it _ st' fuel hst
      cases it with
      | ind d =>
        rw [(hI d rfl).1]
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he
          subst he
          have hr := runs_of_runMachine_fst hst
          unfold checkItem at hr
          obtain ⟨_, s₁, b₁, _, h₂⟩ := Runs.bind_inv hr
          have := runs_checkInd_sort h₂
          show d.sort ≤ 1
          exact this
      | defn d => rw [(hD d rfl).1]; exact h
    · exact h

end Ochr.Meaning.Steps.Machine

namespace Ochr.Meaning.Steps.Form.Top

/-- **`CtxS.sortLe` at every program's declarations** (PROVED, standard axioms; lead161, the orchestrator's ruling R2): no
list of items, at any fuel, has an accepted declaration above `Type₀`. The checker's bound is `checkInd`'s
`if d.sort > 1 then err` (`Check.lean`, "an inductive type is in Prop or Type"): sort 0 is `Prop`, sort 1 is `Type₀`. -/
theorem sortLe_indsOf (cfg : Config) (fuel : Nat) (items : List Item) :
    ∀ d ∈ indsOf cfg fuel items, d.sort ≤ 1 :=
  Steps.Machine.sigAfterFrom_sortLe cfg fuel items ([], []) (fun _ h => by cases h)

/-- **`CtxS.noRefField` at every program's declarations** (PROVED, standard axioms; lead88, RULING-88-3): no list of
items, at any fuel, has an accepted declaration with a field declared a borrow type. The top's start facts read their
`CtxS`'s new clause from this. -/
theorem noRef_indsOf (cfg : Config) (fuel : Nat) (items : List Item) :
    ∀ d ∈ indsOf cfg fuel items, ∀ c j, fieldTermRef d c j = false :=
  Steps.Machine.sigAfterFrom_noRef cfg fuel items ([], []) (fun _ h => by cases h)

/-- **`SortsG` at every program** (PROVED, standard axioms): no list of items, at any fuel, has a data declaration at
`Type₁` among its accepted declarations. -/
theorem sortsG_indsOf (cfg : Config) (fuel : Nat) (items : List Item) : SortsG (indsOf cfg fuel items) :=
  Steps.Machine.sigAfterFrom_sorts cfg fuel items ([], []) (fun _ h => by cases h)

end Ochr.Meaning.Steps.Form.Top
