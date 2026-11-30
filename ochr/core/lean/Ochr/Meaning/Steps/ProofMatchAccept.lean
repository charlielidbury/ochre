import Ochr.Meaning.Steps.ProofMatchDerive

/-!
# The acceptance test of the match on a proof's 7 facts, at real accepted programs (lead61, 2026-11-30; docs/31 D347)

`proofMatchStepG_of` (`Steps/ProofMatchDerive.lean`) derives `ProofMatchStepG` from 7 facts. Here each fact's hypotheses are
INSTANTIATED at the checker's own run of accepted programs (`PMAcc`): the match's entry state (a recorded state), the
match's `eval` from it at the given type, each arm's `bindDataFields`, the arm's run, the state where `conv A E` runs.

**Which programs reach which step.** The brief's smallest program `M0` (`let r : True = match h {…}`) is an ASCRIPTION of
the match, and the checker's `.ascribe` runs a match DIRECTLY (`evalMatchInd fuel' true p ty arms (some A')`, no `eval`
of the match): its step is the ascription's at a match (`AscribeProofMatchStepG`). A match in a `let`'s or `;`'s tail
under an annotation (`M`, `MZ`, `MP`, `MO`: `let r : True = ((); match h {…})`), in an arm of an annotated match on a
proof, a constant's body or a rewrite's term is reached through `eval` with the given type (`ProofMatchStepG`). Since
lead61 (docs/31 D348) both are corollaries of ONE lemma at the shared callee, `proofMatchCore`. The guards below run the
brief's form too (`M0`, `MZ0`, `MP0`, `MO0`), and pin that the two routes, from the same state, leave the same state.

**FINDING (Lean, below): `ProofMatchRunG`'s comparison clause was FALSE as stated** (`convPre_unmeetable`): it asked
`Pre` at the state where `conv A E` runs (the arm's exit) at EVERY assignment agreeing with the entry's below the entry
counter. At `MP` (one constructor with a data field `x : Pr`, the arm matching `x`, which refines `σ0 := MkP(σ1, σ2)` in
place) the arm's exit holds that η record, so `σ1` is referenced at type `Nat` and every assignment sending `σ1` to `•`
breaks `Pre`. Restated (`ProofMatchDerive.lean`): `Pre` at the comparison where it held at the arm body's end (as the
END clause already was); `proofMatchStepG_of` re-derived.
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr PMAcc {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive ExZ : Prop := WZ(n : Nat, e : Eq(Nat, n, Z))
  inductive Pr := MkP(a : Nat, b : Nat)
  inductive WP : Prop := MkWP(x : Pr)
  inductive OP : Prop := o1(x : Pr) | o2(y : Pr)
  def M0 (h : Or2(True, True)) : Nat := (let r : True = match h { inl(p) => refl, inr(q) => refl, }; Z)
  def M (h : Or2(True, True)) : Nat := (let r : True = ((); match h { inl(p) => refl, inr(q) => refl, }); Z)
  def MZ (h : ExZ) : Nat := (let r : True = ((); match h { WZ(n, e) => (let k : Eq(Nat, n, Z) = e; refl), }); Z)
  def MP (h : WP) : Nat := (let r : True = ((); match h { MkWP(x) => (let y = match x { MkP(a, b) => a, }; refl), }); Z)
  def MO (h : OP) : Nat := (let r : True = ((); match h { o1(x) => (let u = match x { MkP(a, b) => a, }; refl), o2(y) => refl, }); Z)
  -- the brief's own form (an ascription of the match, run directly), at the same arms
  def MZ0 (h : ExZ) : Nat := (let r : True = match h { WZ(n, e) => (let k : Eq(Nat, n, Z) = e; refl), }; Z)
  def MP0 (h : WP) : Nat := (let r : True = match h { MkWP(x) => (let y = match x { MkP(a, b) => a, }; refl), }; Z)
  def MO0 (h : OP) : Nat := (let r : True = match h { o1(x) => (let u = match x { MkP(a, b) => a, }; refl), o2(y) => refl, }; Z)
}

namespace Ochr.Meaning.Steps.ProofMatchAcc

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMAcc" PMAcc {} (located := false)).allAsExpected

/-- The recorded states of `nm`'s check (entry or exit, the value and type in flight, the state). -/
def recs (nm : String) : List (Bool × Option (Value × Option Value) × MState) :=
  let r := Ochr.Test.runWith (some Prelude) "PMAcc" PMAcc { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList.filterMap fun e => match e with
      | .state _ x fl st => some (x, fl, st)
      | _ => none
  | none => []

/-- The resolved body of `nm`. -/
def bodyOf (nm : String) : Option Term :=
  let p := Ochr.Test.libOf {} 2000000 PMAcc ++ PMAcc.decls
  match PMAcc.decls.find? (·.name == nm) with
  | some d => match Ochr.Surface.resolveProgram p d with
    | .ok (.defn df) => some df.body
    | _ => none
  | none => none

/-- The match of a body `let r = (((); match …) : True); Z`. -/
def matchOf (nm : String) : Option (Place × String × List (Hint × Term)) :=
  match bodyOf nm with
  | some (.letIn _ (.ascribe (.seq _ (.matchInd q ty arms)) _) _) => some (q, ty, arms)
  | some (.letIn _ (.ascribe (.matchInd q ty arms) _) _) => some (q, ty, arms)
  | _ => none

/-- The match's entry state: the last entry record at the body's frame holding the self slot and `h` only. -/
def entryM (nm : String) : Option MState :=
  ((recs nm).filter fun (x, _, st) => !x && st.env.size == 2 && st.env[1]!.binds.size == 2).getLast?.map (·.2.2)

/-- The given type, `True`. -/
def tT : Value := .tInd "True" []

-- `M0`, the brief's program: the surface makes the annotated `let` an ASCRIPTION of the match, which the checker runs
-- directly (`evalMatchInd … (some A')`), so `ProofMatchStepG` (about `eval (.matchInd …)`) is not what covers it
#guard match bodyOf "M0" with | some (.letIn _ (.ascribe (.matchInd ..) _) _) => true | _ => false
-- the four programs put the match in a `;`'s tail under the annotation, reached through `eval` with the given type
#guard ["M", "MZ", "MP", "MO", "M0", "MZ0", "MP0", "MO0"].all fun nm => (matchOf nm).isSome && (entryM nm).isSome
-- the entry counter is 0 at each (no unknown before the match)
#guard ["M", "MZ", "MP", "MO"].all fun nm => (entryM nm).any (·.absTy.size == 0)

/-- The checker's `eval` of the match from its entry at the given type: the value, the type, the end state. -/
def matchRun (nm : String) : Option (Value × Option Value × MState) :=
  match entryM nm, matchOf nm with
  | some st, some (q, ty, arms) =>
    match runMachine (eval 1000 true (.matchInd q ty arms) none (some tT)) st 1000000 with
    | (.ok (v, T) st', _, _) => some (v, T, st')
    | _ => none
  | _, _ => none

/-- `armAt` up to the comparison (`Machine.evalMatchByType`): the rewritten arm and the arm's type. -/
def armAtM (q : Place) (d : IndDecl) (ps : List Value) (c : Nat) (a0 : Term) : M (Term × Option Value) := do
  let a ← bindDataFields 1000 q d ps c a0
  let (_, T) ← eval 1000 true a none (some tT)
  pure (a, T)

/-- Arm `c` as the checker runs it: its start after `bindDataFields` (`stc`), the rewritten arm `t`, the arm's exit
(`st₁`, where `conv A E` runs) and its type `A`. At several constructors the earlier arms run first in the world. -/
def armRun (nm : String) (c : Nat) : Option (MState × Term × MState × Option Value) :=
  match entryM nm, matchOf nm with
  | some st, some (q, ty, arms) =>
    let prog : M (MState × Term × MState × Option Value) := do
      -- what `evalAt` consumes before the match runs (the one-shot fields the `;` handed its tail)
      modify fun s => { s with headEval := false, tailDecl := none, wantTy := false, deferCallTy := false, tailNext := false }
      accessPath 1000 q
      let (d, ps) ← scrutType 1000 q ty
      if arms.length > 1 then
        let w ← enterWorld
        for i in List.range c do inWorld w (discard (armAtM q d ps i arms[i]!.2))
      let t ← bindDataFields 1000 q d ps c arms[c]!.2
      let stc ← get
      let (_, A) ← eval 1000 true t none (some tT)
      pure (stc, t, ← get, A)
    match runMachine prog st 1000000 with
    | (.ok r _, _, _) => some r
    | _ => none
  | _, _ => none

/-- The binding prefix `bindDataFields` writes (`let g = σ`, `let g = (⋆ : T)`) and the arm after it. -/
def prefixOf : Term → List (Hint × Term) × Term
  | .letIn h u b => match u with
    | .ascribe (.val .proof) (.val _) | .val (.abs _) => let (ls, a) := prefixOf b; ((h, u) :: ls, a)
    | _ => ([], .letIn h u b)
  | t => ([], t)

/-- The unknowns at or above `n₀` a state names (Ω's values, stored types, the goal, the η and generalisation records). -/
def namedAbove (n₀ : Nat) (st : MState) : List Nat :=
  let vs := Env.values st.env ++ (st.env.toList.flatMap fun fr => fr.binds.toList.filterMap (·.ty)) ++ st.goal.toList ++
    st.etaRefs.flatMap (fun (σ, v) => [.abs σ, v]) ++ st.neutrals.flatMap (fun (v, σ) => [v, .abs σ])
  (List.range st.absTy.size).filter fun σ => n₀ ≤ σ && vs.any (·.hasAbs σ)

/-- The number of arms. -/
def nArms (nm : String) : Nat := ((matchOf nm).map (·.2.2.length)).getD 0

-- `ProofMatchRunG`, common and typed parts, at the match's own run: `⋆` at the GIVEN type, the frame's bindings and the
-- goal the entry's (the erased restore), the counters not decreasing
#guard ["M", "MZ", "MP", "MO"].all fun nm => match matchRun nm, entryM nm with
  | some (.proof, some (.tInd "True" []), st'), some st =>
    st'.env.size == st.env.size && st'.env[1]!.binds.size == st.env[1]!.binds.size && st'.goal == st.goal &&
      st.absTy.size ≤ st'.absTy.size && st.nextLoan ≤ st'.nextLoan
  | _, _ => false
-- each arm runs to a type and its prefix binds: `M` one `(⋆ : ⊤)` per arm; `MZ` `n ↦ σ0` and `e ↦ (⋆ : Eq(Nat, σ0, 0))`;
-- `MP` `x ↦ σ0`; `MO` `x ↦ σ0` then (in its world) `y ↦ σ3`
#guard (List.range (nArms "M")).map (fun c => (armRun "M" c).map fun (_, t, _, _) => (prefixOf t).1.length) == [some 1, some 1]
#guard (armRun "MZ" 0).any fun (_, t, _, _) => match (prefixOf t).1 with
  | [(_, .val (.abs 0)), (_, .ascribe (.val .proof) (.val (.tEq .tNat (.abs 0) .zero)))] => true
  | _ => false
#guard (armRun "MP" 0).any fun (_, t, _, _) => match (prefixOf t).1 with | [(_, .val (.abs 0))] => true | _ => false
#guard (List.range (nArms "MO")).map (fun c => (armRun "MO" c).map fun (_, t, _, _) => match (prefixOf t).1 with
  | [(_, .val (.abs σ))] => σ | _ => 99) == [some 0, some 3]
-- `ArmFieldTyG`'s checker part: every data local's unknown is fresh (at or above the entry counter, 0) and typed at the
-- arm's start; `ArmPrefixInvG`'s premise holds (each local `⋆` or an unknown typed there)
#guard ["M", "MZ", "MP", "MO", "M0", "MZ0", "MP0", "MO0"].all fun nm => (List.range (nArms nm)).all fun c => (armRun nm c).any fun (stc, t, _, _) =>
  (prefixOf t).1.all fun (_, u) => match u with
    | .val (.abs σ) => σ < stc.absTy.size
    | .ascribe (.val .proof) (.val _) => true
    | _ => false
-- `ProofMatchRunG`'s START clause (`Pre` and `Rel` at the arm's start at every assignment agreeing below the entry): the
-- arm's start names no unknown at or above the entry counter, so nothing there reads the assignment above it
#guard ["M", "MZ", "MP", "MO", "M0", "MZ0", "MP0", "MO0"].all fun nm => (List.range (nArms nm)).all fun c =>
  (armRun nm c).any fun (stc, _, _, _) => namedAbove 0 stc == []
-- the arm's type is the given type (`conv A E` trivially): `⊤` at every arm
#guard ["M", "MZ", "MP", "MO", "M0", "MZ0", "MP0", "MO0"].all fun nm => (List.range (nArms nm)).all fun c =>
  (armRun nm c).any fun (_, _, _, A) => A == some tT
-- THE COMPARISON CLAUSE as first stated: where `conv A E` runs (the arm's exit) `MP`'s arm leaves its η record
-- `σ0 := MkP(σ1, σ2)`, so `σ0`, `σ1`, `σ2` are named there; `σ1`'s type is `Nat`. At the other programs nothing is named.
#guard ["MP", "MP0"].all fun nm => (armRun nm 0).any fun (_, _, st1, _) =>
  namedAbove 0 st1 == [0, 1, 2] && st1.etaRefs.length == 1 &&
    (match st1.etaRefs[0]!, st1.absTy[1]? with
      | (0, .ind _ _ _ _ _), some Value.tNat => (st1.etaRefs[0]!).2.hasAbs 1
      | _, _ => false)
#guard ["M", "MZ", "M0", "MZ0"].all fun nm => (List.range (nArms nm)).all fun c => (armRun nm c).any fun (_, _, st1, _) => namedAbove 0 st1 == []
-- at several constructors an arm's η record does not reach the next arm's start (the world is left): `MO`'s second arm
#guard ["MO", "MO0"].all fun nm => (armRun nm 1).any fun (stc, _, _, _) => stc.etaRefs == []
-- THE TWO ROUTES (the orchestrator's RULING-61-T2A (a)): the ascription of the match (the brief's form) and the ascription
-- of `((); match …)` (through `eval`), run from the body's entry, leave the same state and return the same pair (the
-- probe also compared the inner calls, `evalMatchInd … (some E)` against `eval (.matchInd …) none (some E)`: they differ
-- only in `curDecl`, the pre-pass's reading of the term being evaluated, which `evalAt` overwrites at every entry before
-- any case reads it)
def ascRun (nm : String) (t : Term) : Option (Value × Option Value × MState) :=
  match ((recs nm).filter fun (x, _, st) => !x && st.env.size == 2 && st.env[1]!.binds.size == 2).head? with
  | some (_, _, st) =>
    let prog : M (Value × Option Value) := do
      modify fun s => { s with headEval := false, tailDecl := none, wantTy := false, deferCallTy := false, tailNext := false, curTail := false }
      eval 1000 true t none none
    match runMachine prog st 1000000 with
    | (.ok (v, T) st', _, _) => some (v, T, st')
    | _ => none
  | none => none
def ascOf (nm : String) : Option Term :=
  match bodyOf nm with | some (.letIn _ u@(.ascribe ..) _) => some u | _ => none
def stSig (st : MState) : String :=
  let bs := st.env.toList.map fun fr => fr.binds.toList.map fun b => s!"{b.val}:{b.ty}:{b.proof}"
  let fl := (st.lastErased, st.lastProof)
  s!"{bs} {st.nextAbs} {st.absTy.toList} {st.etaRefs} {st.refs} {st.neutrals} {st.goal} {st.nextLoan} {fl} {st.erasedDepth} {st.privateDepth}"
#guard [("MZ0", "MZ"), ("MP0", "MP"), ("MO0", "MO")].all fun (d, e) =>
  match (ascOf d).bind (ascRun d), (ascOf e).bind (ascRun d) with
  | some (v, T, st), some (v', T', st') => v == v' && T == T' && stSig st == stSig st'
  | _, _ => false

end Ochr.Meaning.Steps.ProofMatchAcc

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **`Pre` fails at an assignment sending a `Nat` unknown an η record names to `•`** (PROVED): the record makes the
unknown referenced, so `Pre`'s typed assignment asks it to be a number. -/
theorem not_pre_of_etaNat {K : RunCtx} {ρ : Assignment} {st : MState} {σ σ' : Nat} {v : Value}
    (he : (σ', v) ∈ st.etaRefs) (hv : v.hasAbs σ = true) (hT : st.absTy[σ]? = some .tNat) (hρ : ρ σ = .proof) :
    ¬ Pre K ρ st := by
  intro hp
  obtain ⟨hσ, -⟩ := Array.getElem?_eq_some_iff.mp hT
  have hr : st.norm.Refd σ := .eta σ' v he (.inr hv)
  have hm := hp.asg.asg.mem σ hr hσ
  have hty : MState.absTyM K.dm K.M K.Γ ρ st.norm σ = TyM.nat := by
    unfold MState.absTyM
    rw [show st.norm.absTy = st.absTy from rfl, hT]
    rfl
  rw [hty, hρ] at hm
  obtain ⟨a, ha⟩ := hm
  cases ha

/-- **`ProofMatchRunG`'s comparison clause, as first stated, CANNOT BE MET** where the arm's exit holds an η record naming
an unknown of type `Nat` at or above the entry counter `n₀` (PROVED): `Pre` there at EVERY assignment agreeing with `ρ`
below `n₀` is false (send that unknown to `•`). The checker makes such a state at the accepted `MP` (guarded above:
`σ0 := MkP(σ1, σ2)`, `σ1 : Nat`, entry counter 0). -/
theorem convPre_unmeetable {K₀ : RunCtx} {ρ : Assignment} {Δ : Nat → TyS} {n₀ : Nat} {st₁ : MState}
    {σ σ' : Nat} {v : Value} (he : (σ', v) ∈ st₁.etaRefs) (hv : v.hasAbs σ = true) (hT : st₁.absTy[σ]? = some .tNat)
    (hσ : n₀ ≤ σ) :
    ¬ ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ x, x < n₀ → ρ' x = ρ x ∧ Δ' x = Δ x) →
      Pre { K₀ with Δ := Δ' } ρ' st₁ := by
  intro h
  let ρ' : Assignment := fun x => if x < n₀ then ρ x else .proof
  have h1 : ρ' σ = .proof := by simp [ρ', Nat.not_lt.mpr hσ]
  exact not_pre_of_etaNat he hv hT h1 (h ρ' Δ fun x hx => ⟨by simp [ρ', hx], rfl⟩)

end Ochr.Meaning.Steps.Form.Erased
