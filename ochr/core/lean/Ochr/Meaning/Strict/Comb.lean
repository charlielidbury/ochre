import Ochr.Meaning.Strict.OpsPlace

/-!
# The fundamental lemma: what it takes of the context, and the combinators

`FundCtx`: the globals' membership, and no declaration at `Type₁` (the model reads every data
declaration as a `Type₀` code). (The data layer's read lemma `MemReads` is gone: reads are strict,
`Run.ReadGood`.) `ValsOk`: the orchestrator's
decision 5, a precondition on the TERM: each embedded value satisfies the lemma at its `.val`
(discharged by the simulation from an invariant on the code the state holds).

The combinators: a strict clause owes only the state and its label (`fund_strictS`); an erased term
owes its clause's lemma, and is `⋆` at `prop True` (`fund_erasedS`); a statement position runs on a
copy (`fund_stmtIf`).
-/

namespace Ochr.Meaning.Strict
open Ochr.Meaning

/-- **What the fundamental lemma takes of the context.** -/
structure FundCtx (K : RunCtx) : Prop where
  /-- each global's meaning is a member of its type, and holds no borrow (`CtxOk.globals`) -/
  globals : ∀ n, GoodRes K.dm.read (K.C.global n) ∧ (K.C.global n).2.label = none
  /-- no data declaration at `Type₁` (the model reads a data declaration as a `Type₀` code) -/
  sorts : ∀ d ∈ K.Γ, d.sort ≠ 2

mutual
/-- Every value embedded in the term (not inside another value) satisfies `P`; and inside a SEALED BLOCK'S HEAD
(`Value.valsOkSealed`), the body and codomain the reference runs. The principle (lead102, the team lead's ruling on
lead101's false case): what the reference only MEANS is a value, and the predicate stops at it; what the reference RUNS
is term, wherever the checker stores it. A sealed block's head is stored as a closure value, but `runT`'s `.call` clause
runs its body (and its codomain, for the hint) by `SM.blockCall`, never through the closure's meaning; so the predicate
descends there. It descends at the VALUE, not only at a call's head: a block's body is its match with arms selected
(`Term.selectArms`), which can move a value into a call's head, so a predicate keyed to the head would not survive the
block's own construction. -/
def _root_.Ochr.Term.valsOk (P : Value → Prop) : Term → Prop
  | .val v => P v ∧ Value.valsOkSealed P v
  | .assign _ t | .succ t | .ref t => t.valsOk P
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => t.valsOk P ∧ u.valsOk P
  | .matchNat _ z s => z.valsOk P ∧ s.valsOk P
  | .pi _ ds c => Term.valsOkList P ds ∧ c.valsOk P
  | .fix _ _ ds c _ b => Term.valsOkList P ds ∧ c.valsOk P ∧ b.valsOk P
  | .call f as _ => f.valsOk P ∧ Term.valsOkList P as
  | .eq a b c | .id a b c => a.valsOk P ∧ b.valsOk P ∧ c.valsOk P
  | .prim _ as | .tind _ as => Term.valsOkList P as
  | .ctor _ _ _ ps as => Term.valsOkList P ps ∧ Term.valsOkList P as
  | .matchInd _ _ arms => Term.valsOkArms P arms
  | _ => True
termination_by structural t => t

/-- Inside a sealed block's head (`blockHead?`'s shape: a closure of no captures and no `by` with readings recorded):
`valsOk` of its body and codomain, the terms `SM.blockCall` runs; any other value asks nothing more
(`Term.valsOk_blockHead`, `Value.valsOkSealed_of_none`: the two recognitions agree). -/
def _root_.Ochr.Value.valsOkSealed (P : Value → Prop) : Value → Prop
  | .clo [] (.fix _ _ _ c none body) rd => if rd.isEmpty then True else body.valsOk P ∧ c.valsOk P
  | _ => True
termination_by structural v => v

def _root_.Ochr.Term.valsOkList (P : Value → Prop) : List Term → Prop
  | [] => True
  | t :: ts => t.valsOk P ∧ Term.valsOkList P ts
termination_by structural ts => ts

def _root_.Ochr.Term.valsOkArms (P : Value → Prop) : List (Hint × Term) → Prop
  | [] => True
  | (_, t) :: ts => t.valsOk P ∧ Term.valsOkArms P ts
termination_by structural ts => ts
end

/-- lead162: a call's head naming a global by itself (`.val (.gfn _)`, `.const _`): the head case of `Term.headOnlyN`
(lead158 §4), where the call step reads the head and does not run it as a value (`RunCtx.headRun`). -/
def _root_.Ochr.Term.isGlobalHead : Term → Bool
  | .val (.gfn _) | .const _ => true
  | _ => false

mutual
/-- lead162 (lead158 §4): `n` occurs in the term, and in the code of every value embedded in it, only as the head of a
call (`.call (.val (.gfn n)) …`, `.call (.const n) …`); the traversal of `Term.valsOk`. -/
def _root_.Ochr.Term.headOnlyN (n : String) : Term → Bool
  | .val v => v.headOnlyN n
  | .const m => m != n
  | .call f as _ => (f.isGlobalHead || f.headOnlyN n) && Ochr.Term.headOnlyNL n as
  | .assign _ t | .succ t | .ref t => t.headOnlyN n
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => t.headOnlyN n && u.headOnlyN n
  | .matchNat _ z s => z.headOnlyN n && s.headOnlyN n
  | .pi _ ds c => Ochr.Term.headOnlyNL n ds && c.headOnlyN n
  | .fix _ _ ds c _ b => Ochr.Term.headOnlyNL n ds && c.headOnlyN n && b.headOnlyN n
  | .eq a b c | .id a b c => a.headOnlyN n && b.headOnlyN n && c.headOnlyN n
  -- lead165 (the orchestrator's ruling (B), 23 December; lead164 on row 308): the built-in `split f in u` is resolved
  -- to `.prim "split" [.const f, u]` whatever the scope (`Surface.lean`), and its first argument is a NAME, never
  -- evaluated: the reference's clause runs only `u` (`Run.lean`'s `.prim "split" [.const f, u]`), the checker's
  -- `splitTarget` reads only the name. So the name is read as a name: the predicate constrains only `u`.
  | .prim "split" [.const _, u] => u.headOnlyN n
  | .prim _ as | .tind _ as => Ochr.Term.headOnlyNL n as
  | .ctor _ _ _ ps as => Ochr.Term.headOnlyNL n ps && Ochr.Term.headOnlyNL n as
  | .matchInd _ _ arms => Ochr.Term.headOnlyNArms n arms
  | _ => true
termination_by structural t => t

/-- The value's half: a global names `n` only if it is another; held code (a closure's, a function-type value's, a
sealed program's) by `Term.headOnlyN`; every other former its parts. -/
def _root_.Ochr.Value.headOnlyN (n : String) : Value → Bool
  | .gfn m => m != n
  | .clo cs t rd | .tPi cs t rd => Ochr.Value.headOnlyNL n cs && t.headOnlyN n && Ochr.Value.headOnlyNRd n rd
  | .sealed t => t.headOnlyN n
  | .ind _ _ _ ps fs => Ochr.Value.headOnlyNL n ps && Ochr.Value.headOnlyNL n fs
  | .tInd _ ps => Ochr.Value.headOnlyNL n ps
  | .succ w | .borrow _ w | .gloan _ w | .tRef w => w.headOnlyN n
  | .tEq A a b => A.headOnlyN n && a.headOnlyN n && b.headOnlyN n
  | _ => true
termination_by structural v => v

def _root_.Ochr.Term.headOnlyNL (n : String) : List Term → Bool
  | [] => true
  | t :: ts => t.headOnlyN n && Ochr.Term.headOnlyNL n ts
termination_by structural ts => ts

def _root_.Ochr.Term.headOnlyNArms (n : String) : List (Hint × Term) → Bool
  | [] => true
  | (_, t) :: ts => t.headOnlyN n && Ochr.Term.headOnlyNArms n ts
termination_by structural ts => ts

def _root_.Ochr.Value.headOnlyNL (n : String) : List Value → Bool
  | [] => true
  | v :: vs => v.headOnlyN n && Ochr.Value.headOnlyNL n vs
termination_by structural vs => vs

def _root_.Ochr.Value.headOnlyNRd (n : String) : List (DeclInfo × Value) → Bool
  | [] => true
  | (_, v) :: vs => v.headOnlyN n && Ochr.Value.headOnlyNRd n vs
termination_by structural vs => vs
end


/-- **The function under check occurs only as a call's head** (lead162; lead158 §4; the reference's half of fix L1): the
entry condition `Steps.EntryC` carries it for the term under evaluation. Syntactic; tested by Sweep's CH01 (OPEN.md row
303) at every recorded evaluation with a function under check. -/
def _root_.Ochr.Term.CurHeadOnly (K : RunCtx) (t : Term) : Prop :=
  ∀ n b, K.cur = some (n, b) → t.headOnlyN n = true

/-- At an embedded value the entry condition says the value is not the function under check (lead162: what fact 205,
`CurRefUntypedG`, was asked to give). -/
theorem _root_.Ochr.Term.CurHeadOnly.curVal_val {K : RunCtx} {w : Value} (h : (Term.val w).CurHeadOnly K) :
    K.curVal w = false := by
  cases w with
  | gfn g =>
    cases hc : K.isCur g
    · exact hc
    · obtain ⟨b, hb⟩ := RunCtx.isCur_iff.1 hc
      have := h g b hb
      simp [Ochr.Term.headOnlyN, Ochr.Value.headOnlyN] at this
  | _ => rfl

/-- The same, as `ValAgreeG`'s premise reads it. -/
theorem _root_.Ochr.Term.CurHeadOnly.val_ne {K : RunCtx} {w : Value} (h : (Term.val w).CurHeadOnly K) :
    ∀ g, w = .gfn g → K.cur.map (·.1) ≠ some g := by
  intro g hw hc
  subst hw
  obtain ⟨⟨n, b⟩, hcur, hn⟩ := Option.map_eq_some_iff.1 hc
  simp only at hn
  subst hn
  have := h n b hcur
  simp [Ochr.Term.headOnlyN, Ochr.Value.headOnlyN] at this

/-- **Descent** (lead162): a sub-term whose predicate follows from the term's (at a congruence former, by unfolding:
`fun _ h => by simp_all [Ochr.Term.headOnlyN]`). -/
theorem _root_.Ochr.Term.CurHeadOnly.of_imp {K : RunCtx} {t u : Term} (h : t.CurHeadOnly K)
    (himp : ∀ n, t.headOnlyN n = true → u.headOnlyN n = true) : u.CurHeadOnly K :=
  fun n b hc => himp n (h n b hc)

/-- `K` changed in a field other than `cur` keeps it (the composite steps' `{ K with Δ := Δ' }`). -/
theorem _root_.Ochr.Term.CurHeadOnly.of_cur {K K' : RunCtx} {t : Term} (hc : K'.cur = K.cur) (h : t.CurHeadOnly K) :
    t.CurHeadOnly K' := fun n b h' => h n b (hc ▸ h')

/-- **Membership, at an arm** (lead163): the arm a match selects (`arms[c]? = some (x, a)`) names `n` only as a call's
head if the arms do (`Term.headOnlyNArms`); with `CurHeadOnly.of_imp`, the descent to a match's arm. -/
theorem _root_.Ochr.Term.arms_get_headOnlyN {n : String} : ∀ {arms : List (Hint × Term)} {c : Nat} {x : Hint} {a : Term},
    arms[c]? = some (x, a) → Ochr.Term.headOnlyNArms n arms = true → a.headOnlyN n = true
  | [], _, _, _, e, _ => by simp at e
  | (x', a') :: rest, c, x, a, e, h => by
    simp only [Ochr.Term.headOnlyNArms, Bool.and_eq_true] at h
    cases c with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, rfl⟩ := e; exact h.1
    | succ c => simp only [List.getElem?_cons_succ] at e; exact Ochr.Term.arms_get_headOnlyN e h.2

/-- **Membership, at a list element** (lead163): an element of a list of terms (a call's argument, a constructor's
field) names `n` only as a call's head if the list does (`Term.headOnlyNL`). -/
theorem _root_.Ochr.Term.headOnlyNL_of_mem {n : String} : ∀ {ts : List Term} {t : Term},
    t ∈ ts → Ochr.Term.headOnlyNL n ts = true → t.headOnlyN n = true
  | [], _, hm, _ => by simp at hm
  | t' :: ts, t, hm, h => by
    simp only [Ochr.Term.headOnlyNL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact h.1
    · exact Ochr.Term.headOnlyNL_of_mem hm' h.2

/-- **`valsOk` reads `blockHead?`'s recognition** (so the two cannot drift): at a sealed block's head it gives `valsOk`
of the body and codomain `blockHead?` returns. -/
theorem _root_.Ochr.Term.valsOk_blockHead {P : Value → Prop} {f : Term} {x}
    (hb : blockHead? f = some x) (h : f.valsOk P) : x.1.1.valsOk P ∧ x.1.2.1.valsOk P := by
  unfold blockHead? at hb
  split at hb
  · split at hb
    · cases hb
    · rename_i hrd; cases hb; simp only [Term.valsOk, Value.valsOkSealed, hrd] at h; exact h.2
  · cases hb

/-- At a value `blockHead?` does not recognise, `valsOkSealed` asks nothing. -/
theorem _root_.Ochr.Value.valsOkSealed_of_none {P : Value → Prop} {v : Value} (hb : blockHead? (.val v) = none) :
    v.valsOkSealed P := by
  revert hb
  rw [Value.valsOkSealed.eq_def]
  split
  · rename_i c body rd
    intro hb
    by_cases hrd : rd.isEmpty
    · simp [hrd]
    · simp [blockHead?, hrd] at hb
  · intro; trivial

theorem _root_.Ochr.Term.valsOkList_mem {P : Value → Prop} : ∀ {ts : List Term}, Term.valsOkList P ts → ∀ t ∈ ts, t.valsOk P
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: ts, ⟨h1, h2⟩, t', h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact Term.valsOkList_mem h2 t' h

/-! ### The function under check as a value (lead167's design (F), §2.2; lead168: DEFINITIONS ONLY, MEASURED FIRST)

lead167 recommended F1 (`Term.SelfHeadOnly`, a new conjunct of `EntryC`), F2 (`WFSelf`, a clause of `Inv`) and F2'
(`Value.CurFree`, a fourth conjunct of `EvalAt`'s conclusion). The orchestrator adopted them (23 December) on the
condition that nothing is built on them until they are measured on the checker's own runs: Sweep's rows SF01 (F1),
SF02 (F2), SF03 (F2'), `OPEN.md`. No statement reads them yet. Each has a Bool mirror the tool runs (`…B`), with the
lemma tying the two where it is a few lines. -/

/-- The self slot is at variable index `o` of the top frame (the frame a term's places read): the binding there carries
a mark (`recUid`; D139/D148: only a function's binding of itself does). -/
def _root_.Ochr.MState.SelfAt (st : MState) (o : Nat) : Prop :=
  ∃ fr b, st.env.back? = some fr ∧ fr.binds[fr.binds.size - 1 - o]? = some b ∧ o < fr.binds.size ∧ b.recUid.isSome

/-- `MState.SelfAt`'s mirror: the indices of the top frame's marked bindings. -/
def _root_.Ochr.MState.selfSlots (st : MState) : List Nat :=
  match st.env.back? with
  | some fr => (List.range fr.binds.size).filter fun o =>
      (fr.binds[fr.binds.size - 1 - o]?.map (·.recUid.isSome)).getD false
  | none => []

theorem _root_.Ochr.MState.selfAt_iff {st : MState} {o : Nat} : st.SelfAt o ↔ o ∈ st.selfSlots := by
  unfold MState.SelfAt MState.selfSlots
  cases hb : st.env.back? with
  | none => simp
  | some fr =>
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨fr', b, he, hg, ho, hu⟩
      cases he
      exact ⟨ho, by simp [hg, hu]⟩
    · rintro ⟨ho, hg⟩
      cases h : fr.binds[fr.binds.size - 1 - o]? with
      | none => simp [h] at hg
      | some b => exact ⟨fr, b, rfl, h, ho, by simpa [h] using hg⟩

/-- **(F1) At the self slot's index the term reads it only as a call's head** (the checker's fix L1, `headOnly`, by
POSITION: `p.root == d + o`, shifted under the term's binders), except at an IN-PLACE read (a call's head, a block's
read-only capture: `st.inPlace`/`st.headEval`). -/
def _root_.Ochr.Term.SelfHeadOnly (st : MState) (t : Term) : Prop :=
  (st.inPlace || st.headEval) = false → ∀ o, st.SelfAt o → headOnly (fun d p => p.root == d + o) 0 t = true

/-- F1 without its guard, the mirror the tool runs (so it can print the flags where only the guard saves it). -/
def _root_.Ochr.Term.selfHeadOnlyRaw (st : MState) (t : Term) : Bool :=
  st.selfSlots.all fun o => headOnly (fun d p => p.root == d + o) 0 t

theorem _root_.Ochr.Term.selfHeadOnly_of_raw {st : MState} {t : Term} (h : t.selfHeadOnlyRaw st = true) :
    t.SelfHeadOnly st := fun _ o ho => List.all_eq_true.1 h o (MState.selfAt_iff.1 ho)

/-- **(F2, WF-Self) Every unmarked binding's value and stored type name a function under check only at a call's head**
(`Value.headOnlyN`: inside held code, as a global head), the functions under check read off the [Rec] stack. The marked
binding (the self slot) is the exception. Temporaries are not in it: a call's head temporary holds `.gfn f` while the
arguments run (CH02's mechanism (B)); the arguments' freedom is `Value.CurFree`, a conclusion. -/
def _root_.Ochr.MState.WFSelf (st : MState) : Prop :=
  ∀ c ∈ st.recStack, ∀ n, c.fn = .gfn n → ∀ (f i : Nat) (fr : Frame) (b : Binding), st.env[f]? = some fr → fr.binds[i]? = some b →
    b.recUid = none → b.val.headOnlyN n = true ∧ b.ty.all (·.headOnlyN n) = true

/-- `MState.WFSelf`'s mirror: the violations, as (function, frame, slot, binding). -/
def _root_.Ochr.MState.wfSelfBad (st : MState) : List (String × Nat × Nat × Binding) :=
  (st.recStack.filterMap fun c => match c.fn with | .gfn n => some n | _ => none).flatMap fun n =>
    st.env.toList.zipIdx.flatMap fun (fr, f) => fr.binds.toList.zipIdx.filterMap fun (b, i) =>
      if b.recUid.isNone && !(b.val.headOnlyN n && b.ty.all (·.headOnlyN n)) then some (n, f, i, b) else none

/-- **(F2') A value that is not an in-place read names the function under check only at a head.** -/
def _root_.Ochr.Value.CurFree (K : RunCtx) (v : Value) : Prop := ∀ n b, K.cur = some (n, b) → v.headOnlyN n = true

section
variable {dm : DataModel} {Γ : List IndDecl} {φ : Future}

/-- A run keeps the invariant, and its result's label records its type and is live or unread. -/
def PresLab (dm : DataModel) (Γ : List IndDecl) (φ : Future) (x : SM Res) : Prop :=
  ∀ s s' r, SGood dm Γ φ s → x s = some (r, s') → LabOk dm s' r ∧ LoU s' r.2.label ∧ SGood dm Γ φ s'

theorem FundAt.presLab {x : SM Res} (h : FundAt dm Γ φ x) : PresLab dm Γ φ x :=
  fun s s' r hs hx => (h s s' r hs hx).2

theorem ite_none_some {α : Type _} {p : Prop} [Decidable p] {a : Option α} {b : α}
    (h : (if p then a else none) = some b) : p ∧ a = some b := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

theorem strictS_some {R : DataRead} {x : SM Res} {s s' : SState} {r : Res} (h : SM.strictS R x s = some (r, s')) :
    x s = some (r, s') ∧ r.1 ∈ₛ[R] r.2.m := by
  unfold SM.strictS at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p =>
    rw [hx] at h
    obtain ⟨r0, s0⟩ := p
    simp only at h
    by_cases hm : r0.1 ∈ₛ[R] r0.2.m
    · rw [if_pos hm] at h; cases h; exact ⟨rfl, hm⟩
    · rw [if_neg hm] at h; cases h

/-- **A strict clause**: its result is a member by its test. -/
theorem fund_strictS {x : SM Res} (hx : PresLab dm Γ φ x) : FundAt dm Γ φ (SM.strictS dm.read x) := by
  intro s s' r hs h
  obtain ⟨h, hm⟩ := strictS_some h
  exact ⟨.inl hm, hx s s' r hs h⟩

theorem proof_mem_true (R : DataRead) : Sem.proof ∈ₛ[R] TyM.prop True := ⟨⟨trivial⟩, rfl⟩

/-- An erased proof's run, taken apart: its clause ran (on a copy) to `⋆`. -/
theorem erasedS_proof_some {fl : Bool × Bool} {x : SM Res} {s s' : SState} {r : Res} (hp : fl.2 = true)
    (h : SM.erasedIf fl x s = some (r, s')) :
    ∃ T s₁, x s = some ((.proof, T), s₁) ∧ r = (.proof, .plain (TyM.prop True)) ∧ s' = s := by
  unfold SM.erasedIf at h
  rw [if_pos hp] at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p =>
    rw [hx] at h
    obtain ⟨⟨v, T⟩, s₁⟩ := p
    cases v <;> simp only [reduceCtorEq] at h
    cases h
    exact ⟨T, s₁, rfl, rfl, rfl⟩

/-- **A proof's run means its proposition is true**: where the clause obeys the lemma, an erased proof
that runs ran its clause to `⋆` at a type of which `⋆` is a member, or at `err` (a field of `⋆`). -/
theorem erasedS_clause_true {fl : Bool × Bool} {x : SM Res} (hx : FundAt dm Γ φ x) (hp : fl.2 = true)
    {s s' : SState} {r : Res} (hs : SGood dm Γ φ s) (h : SM.erasedIf fl x s = some (r, s')) :
    ∃ T s₁, x s = some ((.proof, T), s₁) ∧ (Sem.proof ∈ₛ[dm.read] T.m ∨ T.m = TyM.err) := by
  obtain ⟨T, s₁, hx₁, -, -⟩ := erasedS_proof_some hp h
  refine ⟨T, s₁, hx₁, ?_⟩
  rcases (hx s s₁ _ hs hx₁).1 with hg | hg | ⟨he, -⟩
  · exact .inl hg
  · cases hg
  · exact .inr he

/-- **An erased term**: a proof is `⋆` at `prop True`, the state unchanged; a statement is its
clause's, label dropped, the state unchanged; otherwise the clause itself. -/
theorem fund_erasedS {fl : Bool × Bool} {x : SM Res} (hx : FundAt dm Γ φ x) : FundAt dm Γ φ (SM.erasedIf fl x) := by
  intro s s' r hs h
  by_cases hp : fl.2 = true
  · obtain ⟨T, s₁, -, rfl, hss⟩ := erasedS_proof_some hp h
    exact ⟨.inl (proof_mem_true _), (fun l hl => by cases hl), (fun l hl => by cases hl), hss ▸ hs⟩
  · have h' : SM.stmtIf fl.1 x s = some (r, s') := by
      unfold SM.erasedIf at h; rw [if_neg hp] at h; exact h
    rcases SM.stmtIf_some h' with ⟨-, h'⟩ | ⟨-, hss, hl, r₀, s₀, h0, rfl⟩
    · exact hx s s' r hs h'
    · exact ⟨(hx s s₀ r₀ hs h0).1, (fun l hl' => by cases hl'), (fun l hl' => by cases hl'), hss ▸ hs⟩

end

end Ochr.Meaning.Strict
