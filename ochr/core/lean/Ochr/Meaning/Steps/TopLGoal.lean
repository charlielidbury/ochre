import Ochr.Meaning.Steps.TopL
import Ochr.Meaning.Steps.TopICheck

/-!
# The acceptance test at `L`: the checker's runs at `L`'s types (lead56)

The model signature, the parameters' readings, `L`'s class (proofs: its calls and its body are erased), and the goal's
evaluation (`Eq(Nat, σ0, σ0)` to `⊤`, [Eq-refl]), each inverted at every fuel and budget: by the kernel below the fuel
and budget the run needs (exhausted) and at and above them (the outcome computed).
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.Top.RT (runs_inv_eval runs_false_eval)

theorem runs_modelSignature_L {st st' : MState} {b : Nat} {m : Bool}
    (h : Runs (modelSignature [⟨"n"⟩] [.nat] codL) st b m st') : m = false ∧ st' = st := by
  rcases b with _ | b
  · exact (runs_false_eval h fun _ => ⟨_, rfl⟩).elim
  · exact runs_inv_eval h fun _ => rfl

theorem runs_typeDecl_codL {k : Nat} {ns : List String} {st st' : MState} {b : Nat} {d : DeclInfo}
    (h : Runs (Ochr.typeDecl k false [.other] ns codL) st b d st') : d = .prop ∧ st' = st := by
  rcases k with _ | _ | _ | _ | k
  all_goals first
    | exact (runs_false_eval h fun _ => ⟨_, rfl⟩).elim
    | exact runs_inv_eval h fun _ => rfl

theorem runs_paramDecls_L {k : Nat} {h : Hint} {st st' : MState} {b : Nat} {r : List DeclInfo × DeclInfo}
    (hr : Runs (Ochr.paramDecls k [] [] [h] [.nat] codL) st b r st') : r = ([.other], .prop) ∧ st' = st := by
  cases k with
  | zero => unfold Ochr.paramDecls at hr; simp only [runs_exhausted_iff] at hr
  | succ k =>
    unfold Ochr.paramDecls at hr
    obtain ⟨cs, s₁, b₁, hc, h₁⟩ := Runs.bind_inv hr
    have := runs_keep (keep_capReadings _ _) hc; subst this
    have hcs : cs = [] := by
      unfold capReadings at hc; simp only [List.length_nil, Nat.lt_irrefl, if_false] at hc
      exact (runs_pure_inv (by simpa using hc)).1
    subst hcs
    obtain ⟨r', s₂, b₂, ht, h₂⟩ := Runs.bind_inv h₁
    obtain ⟨e1, e2, rfl⟩ := runs_telescope_nat ht
    obtain ⟨d, s₃, b₃, hd, h₃⟩ := Runs.bind_inv h₂
    rw [e1] at hd
    obtain ⟨rfl, rfl⟩ := runs_typeDecl_codL hd
    obtain ⟨rfl, rfl⟩ := runs_pure_inv h₃
    simp [e1]

/-- `L`'s type `Π(n : Nat). Eq(Nat, n, n)`. -/
def piL : Value := .tPi [] (.pi [⟨"n"⟩] [.nat] codL) []

/-- `Π(n : Nat). Eq(Nat, n, n)` is a function type whose calls return proofs (class `2`). -/
theorem runs_fnClass_piL {k : Nat} {st st' : MState} {b c : Nat} (h : Runs (Ochr.fnClass k piL) st b c st') :
    c = 2 ∧ st' = st := by
  cases k with
  | zero => unfold Ochr.fnClass at h; simp only [runs_exhausted_iff] at h
  | succ k =>
    unfold Ochr.fnClass piL at h
    simp only [codL] at h
    obtain ⟨cs, s₁, b₁, hc, h₁⟩ := Runs.bind_inv h
    have := runs_keep (keep_capReadings _ _) hc; subst this
    have hcs : cs = [] := by
      unfold capReadings at hc; simp only [List.length_nil, Nat.lt_irrefl, if_false] at hc
      exact (runs_pure_inv (by simpa using hc)).1
    subst hcs
    obtain ⟨r, s₂, b₂, ht, h₂⟩ := Runs.bind_inv h₁
    obtain ⟨e1, -, rfl⟩ := runs_telescope_nat ht
    obtain ⟨d, s₃, b₃, hd, h₃⟩ := Runs.bind_inv h₂
    rw [e1] at hd
    obtain ⟨rfl, rfl⟩ := runs_typeDecl_codL hd
    exact runs_pure_inv h₃

/-- The state `checkFix` evaluates `L`'s codomain in: the parameter `n ↦ σ0 : Nat` in the frame, Σ empty, the stage's
declarations `I`, the mark counter `nr`, the check's mode. -/
def stG (I : List IndDecl) (nr : Nat) : MState :=
  { env := ((#[{ }] : Array Frame).push { }).modify (((#[{ }] : Array Frame).push { }).size - 1) fun fr =>
          { binds := fr.binds.push { hint := { name := "n" }, ty := some Value.tNat, val := Value.abs 0 },
            temps := fr.temps, tempTys := fr.tempTys },
    inds := I, nextAbs := 0 + 1, absTy := #[].push Value.tNat, absDecl := #[].push DeclInfo.other, nextRecUid := nr,
    typing := true }

/-- **`L`'s goal: `Eq(Nat, σ0, σ0)` evaluates to `⊤`, the state as it was** (CHECKER; a NAMED FACT, guarded below
by running the checker over a grid of fuels, budgets, declarations and mark counters: `goalLG_guard`). `mkEqM`'s
[Eq-refl]: `conv σ0 σ0` succeeds at once (`v == w`), so `Eq` computes to `vTrue`; `evalType` runs on a private copy,
which `restoreKeep` undoes but for counters the run does not move (no fresh name, no mark). NOT proved: the inversion by
the kernel at symbolic fuel and budget (`runs_inv_eval … fun _ => rfl` after splitting fuel below `10` and budget
below `4`, as `runs_absAt_nat`) exhausts the elaborator's memory (24 GB at one case, measured); a structural inversion
needs `evalAt`'s peel at `.eq`, a typed place read on a copy, `expectTy` and `mkEqM`, none of which is stated yet. -/
def GoalLG : Prop :=
  ∀ (I : List IndDecl) (nr k b : Nat) (g : Value) (s : MState),
    Runs (Ochr.evalType k codL) (stG I nr) b g s → g = .tInd "True" [] ∧ s = stG I nr

namespace Guard
open Ochr.Meaning.Regress.GenNeutralContent (outSt outVal isOk)

/-- What `restoreKeep` takes from the run (the rest is the saved state's): the counters and records. -/
def keepsAsWas (s s₀ : MState) : Bool :=
  s.nextRecUid == s₀.nextRecUid && s.nextAbs == s₀.nextAbs && s.nextLoan == s₀.nextLoan &&
    s.neutrals.length == s₀.neutrals.length && s.etaRefs.length == s₀.etaRefs.length &&
    s.absTy.size == s₀.absTy.size && s.absDecl.size == s₀.absDecl.size && s.recStack.length == s₀.recStack.length

/-- One point of the grid: exhausted, or `⊤` with the state as it was. -/
def point (I : List IndDecl) (nr k b : Nat) : Bool :=
  match (runMachine (Ochr.evalType k codL) (stG I nr) b).1 with
  | .ok g s => (g == .tInd "True" []) && keepsAsWas s (stG I nr)
  | .exhausted _ => true
  | .fail _ => false

/-- The grid: fuels and budgets `0..15`, the empty and the library's declarations, two mark counters; and success
at the largest fuel and budget (the grid is not vacuous). -/
theorem goalLG_guard : ((List.range 16).all fun k => (List.range 16).all fun b =>
    point [] 0 k b && point libInds 7 k b) = true ∧
    (match (runMachine (Ochr.evalType 15 codL) (stG libInds 7) 15).1 with | .ok _ _ => true | _ => false) = true := by
  native_decide

end Guard

end Ochr.Meaning.Steps.Form.Top.LT
