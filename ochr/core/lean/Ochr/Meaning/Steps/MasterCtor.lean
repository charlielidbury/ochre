import Ochr.Meaning.Steps.MasterSucc
import Ochr.Meaning.Steps.MasterKind
import Ochr.Meaning.Steps.MatchModel

/-!
# The constructor application, unerased (lead81, task 3; docs/31 D418)

`StepCtor` (`Master.lean`) at a constructor the table reads as no proof: `evalCtor` (`Machine.lean`) against the
reference's `.ctor` clause (`Run.lean`: `runParams`, `runFields`, `ctorOut` under `strictS`).

**What the run does, measured first** (`lake exe sweep --evalat --private`, rows Q00 to Q03, every covered unerased
run: 5,112). The checker's run is cut at four seams, and the facts below are stated there:
1. the PREFIX (`ctorHead`): the declaration; the written parameters, each on a private copy (`evalParams`), and their
   checks (`checkParams`, private); the hint forced where no parameter is written (`forceHint`); the parameters known
   before the fields (`sol`). Ω is kept (Q01: the first field starts on the entry's Ω, 0 violations).
2. per field `i`, the HINT (`ctorHintRun`): where `argTakesHint` says so, the field's declared type at the parameters
   known so far and the earlier fields, computed on a private copy (`fieldTypeAt`: it binds the earlier fields WITHOUT
   their reading, so the general statement cannot be applied inside it, and its own fact describes it); 842 hinted
   field runs, each hint a clean type below the counter (Q02);
3. per field, the FIELD's run (`eval` at that hint), where the induction hypothesis applies; then the parameters solved
   from its type (`ctorSolStep`) and its value pushed as a temporary (Q01: every field once, in order, over the earlier
   fields' temporaries);
4. the TAIL (`ctorTail`): where typed, each field's type against its declared type at the parameters and the earlier
   fields (`fieldTypesOf`, `expectTy`); the temporaries popped; the value `C(ps; ws)` and, typed, the type
   `ty(ps)` (Q01, Q03: a constructor of a declared data type with all its parameters, 0 violations).
Its shape (Q00): 92% of the runs write no parameter; 650 runs hand some field a hint.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The checker's seams, as `M` programs that are `evalCtor`'s own lines -/

/-- Seam 1: `evalCtor`'s lines before the field loop. Returns the declaration, the parameters known before the
fields, and the written parameters' values. -/
def ctorHead (fuel : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term)
    (hint : Option Value) : M (IndDecl × Array (Option Value) × Array Value × Bool × Bool) := do
  let d ← Ochr.lookupInd ty
  if d.declaring then err (d.declaringMsg s!"the constructor {h.name}")
  if d.abstract && (← Ochr.atRuntime) then
    err s!"[K3] the constructor {h.name} of the abstract type {ty} at runtime, outside model code (an `implemented by` body, or a function taking or returning an unsized value)"
  let some (_, fields) := d.ctors[c]? | err s!"{ty} has no constructor {c}"
  if fields.length != as.length then err s!"{h.name} takes {fields.length} fields, given {as.length}"
  let np := d.params.length
  if !pts.isEmpty && pts.length != np then err s!"{h.name} takes {np} parameters, given {pts.length}"
  let (evs, etys) ← Ochr.evalParams fuel ty pts typed
  if typed && !pts.isEmpty then Ochr.checkParams fuel d ty evs etys
  let hint ← if pts.isEmpty then Ochr.forceHint fuel hint else pure hint
  let sol : Array (Option Value) := if !pts.isEmpty then evs.map some else match hint with
    | some (.tInd m ps) => if m == ty && ps.length == np then (ps.map some).toArray else Array.replicate np none
    | _ => Array.replicate np none
  let stmtC ← Ochr.ctorIsProof ty
  let want ← Ochr.wanted
  pure (d, sol, evs, stmtC, want)

/-- Seam 2: field `i`'s hint (`evalCtor`'s `fh`): its declared type at the known parameters and the earlier fields'
values, on a private copy, where `Ochr.argTakesHint` says the field takes one. -/
def ctorHintRun (fuel : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat)
    (earlier : List Value) (a : Term) : M (Option Value) := do
  if ← Ochr.argTakesHint fuel typed false a then Ochr.fieldTypeAt fuel d sol c i earlier else pure none

/-- Seam 3's second half: the parameters solved from the field's returned type (`evalCtor`'s `sol` update; D105). -/
def ctorSolStep (fuel : Nat) (np : Nat) (FT : Term) (T : Option Value) (sol : Array (Option Value)) :
    M (Array (Option Value)) := do
  if let some T := T then
    if sol.any (·.isNone) then
      return Ochr.unifyParams np (← Ochr.inferFrom fuel FT) T sol
  pure sol

/-- Seam 4: `evalCtor`'s lines after the field loop, given the fields' returned types, the parameters solved and the
written ones: the typed checks, the temporaries popped, the value and the type. -/
def ctorTail (fuel : Nat) (typed want : Bool) (ty : String) (c : Nat) (h : Hint) (d : IndDecl) (pts : List Term)
    (evs : Array Value) (sol : Array (Option Value)) (tys : List (Option Value)) (k : Nat) :
    M (Value × Option Value) := do
  let ws ← Ochr.topTemps k
  if !typed then
    let ws ← Ochr.popTemps k
    let T := if want && sol.all (·.isSome) then some (Value.tInd ty (sol.toList.filterMap id)) else none
    let ps := if pts.isEmpty && sol.all (·.isSome) then sol.toList.filterMap id else evs.toList
    return (.ind ty c h ps ws.toList, T)
  let mut ps := #[]
  for (s, (ph, _)) in sol.toList.zip d.params do
    match s with
    | some p => Ochr.noBorrowParam ty p; ps := ps.push p
    | none => err s!"cannot infer the parameter {ph.name} of {h.name}"
  for (T, (fname, FT)) in tys.zip (← Ochr.fieldTypesOf fuel d ps.toList c ws.toList) do
    Ochr.expectTy fuel s!"field {fname} of {h.name}" T FT
  let ws ← Ochr.popTemps k
  pure (.ind ty c h ps.toList ws.toList, some (.tInd ty ps.toList))

/-- Seams 2 and 3, field `i` on: `evalCtor`'s field loop as the checker runs it. Each field: its hint (`ctorHintRun`,
on a private copy), the flag `demand` writes, its run at that hint (a statement position only for a proof
constructor's, `stmtArgIf`), the parameters solved from its type (`ctorSolStep`), its value pushed as a temporary
(`pushTemp` is `withTempT`, `Machine.runs_pushTemp_inv`). -/
inductive CtorLoop (fuel : Nat) (typed stmtC wantFields : Bool) (d : IndDecl) (c : Nat) :
    Nat → Array (Option Value) → List Value → List (Option Value) → List Term → MState →
    Array (Option Value) → List Value → List (Option Value) → MState → Prop
  | nil {i : Nat} {sol : Array (Option Value)} {ws0 : List Value} {tys : List (Option Value)} {st : MState} :
      CtorLoop fuel typed stmtC wantFields d c i sol ws0 tys [] st sol ws0 tys st
  | cons {i : Nat} {sol sol' solF : Array (Option Value)} {ws0 wsF : List Value} {tys tysF : List (Option Value)}
      {a : Term} {as : List Term} {st sH s₁ s₂ stF : MState} {fh : Option Value} {w : Value} {T : Option Value}
      {FT : Term} {bH b₁ b₂ : Nat} :
      fieldTerm d c i = some FT →
      Runs (ctorHintRun fuel typed d sol c i ws0 a) st bH fh sH →
      Runs (stmtArgIf fuel stmtC a (Ochr.eval fuel typed a fh)) { sH with wantTy := wantFields } b₁ (w, T) s₁ →
      Runs (ctorSolStep fuel d.params.length FT T sol) s₁ b₂ sol' s₂ →
      CtorLoop fuel typed stmtC wantFields d c (i + 1) sol' (ws0 ++ [w]) (tys ++ [T]) as (s₂.withTempT w T)
        solF wsF tysF stF →
      CtorLoop fuel typed stmtC wantFields d c i sol ws0 tys (a :: as) st solF wsF tysF stF

/-- **F1. `CtorRunG`: `evalCtor`, cut at its seams** (CHECKER alone; the inversion of `Machine.evalCtor`; STATED, to be
proved by unfolding as `Machine.evalAt_inv` was; row Q01, gating: every field once, in order, over the earlier fields'
temporaries, the prefix keeping Ω, the value and type built from the fields, the temporaries popped). -/
def CtorRunG : Prop :=
  ∀ (m : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term) (hint : Option Value)
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value),
    Runs (Ochr.evalCtor (m + 1) typed ty c h pts as hint) st bh (v, T?) st' →
    ∃ (d : IndDecl) (sol₀ solF : Array (Option Value)) (evs : Array Value) (stmtC want : Bool) (stF stE : MState)
      (ws : List Value) (tys : List (Option Value)) (b₀ b₁ : Nat),
      Runs (ctorHead m typed ty c h pts as hint) st b₀ (d, sol₀, evs, stmtC, want) stF ∧
      CtorLoop m typed stmtC (typed || (pts.isEmpty && 0 < d.params.length)) d c 0 sol₀ [] [] as stF solF ws tys stE ∧
      Runs (ctorTail m typed want ty c h d pts evs solF tys as.length) stE b₁ (v, T?) st'

/-! ## The reference's side, at the same seams -/

/-- The type the reference hands field `i` (`runFields`'s `T`, copied): the declared field type at the record known
before the fields, or at the parameters solved so far where they are all the type reads, where the field is
`argHinted`; else no hint. -/
noncomputable def fieldHintR (K : RunCtx) (d : IndDecl) (c i : Nat) (rh : Option Rec) (msol : List (Option Sem))
    (mearlier : List Sem) (a : Term) : TyS :=
  if a.argHinted then (match rh with
    | some r => .plain (K.dm.fieldTyR d r c i mearlier)
    | none => match fieldTerm d c i with
      | some FT =>
        if FT.freeVars.all (fun j => d.params.length ≤ j || (msol.getD (d.params.length - 1 - j) none).isSome) then
          .plain (K.dm.fieldTy d (solved msol) c i mearlier)
        else .plain TyM.err
      | none => .plain TyM.err) else .plain TyM.err

/-- The record the reference knows before the fields (the `.ctor` clause's `rh`), from the written parameters'
meanings `psM` and the constructor's hint. -/
noncomputable def ctorRecBefore (K : RunCtx) (d : IndDecl) (ty : String) (pts : List Term) (psM : List Sem)
    (hint : TyS) : Option Rec :=
  if !pts.isEmpty || d.params.isEmpty then some (K.dm.recOf d psM) else
    match hint.data with
    | some (n, r) => if n = ty then some r else none
    | none => none

/-- **What the checker and the reference know at field `i`, and that they agree**: the record the reference knows
before the fields is the one the checker's known parameters mean; where it knows none, each parameter is solved on
both sides alike, at the meaning; each earlier field value means the reference's earlier field result; and (since
RULING-81-L1b) every known parameter value names only unknowns and labels of the state `st` (row Q10). -/
def CtorAlign (K : RunCtx) (ρ : Assignment) (ψ : Future) (st : MState) (d : IndDecl) (sol : Array (Option Value))
    (earlier : List Value) (rh : Option Rec) (msol : List (Option Sem)) (mres : List Res) : Prop :=
  sol.size = d.params.length ∧ msol.length = d.params.length ∧
  (∀ r, rh = some r → ∃ ps : List Value, sol.toList = ps.map some ∧ r = K.dm.recOf d (meanParams K ρ ψ d 0 [] ps)) ∧
  (rh = none → ∀ j : Nat, ((sol[j]?).join).isSome = ((msol[j]?).join).isSome) ∧
  (rh = none → (∀ j : Nat, j < sol.size → ((sol[j]?).join).isSome) →
    ∃ ps : List Value, sol.toList = ps.map some ∧ solved msol = meanParams K ρ ψ d 0 [] ps) ∧
  earlier.length = mres.length ∧
  (∀ (j : Nat) (w : Value) (r : Res), earlier[j]? = some w → mres[j]? = some r → meanV K ρ ψ r.2 w = r.1) ∧
  -- RULING-81-L1b: every known parameter value names only the state's unknowns and labels (the checker keeps the known
  -- parameters only in `evalCtor`'s local array, which no clause of the state reaches), so the alignment moves across
  -- an extension (`meanV_congrA`, `meanParams_congrA`). The loans clause is `hasLoanM` (lead82): every loan the value's
  -- MEANING reads (`meanV_congr`), closures' recorded readings included, which `Value.loans` skips; as first written
  -- (`∀ l ∈ p.loans`) it did not move the alignment's future
  ∀ (j : Nat) (p : Value), sol[j]? = some (some p) →
    (∀ σ, p.hasAbs σ = true → σ < st.absTy.size) ∧ ∀ l, p.hasLoanM l = true → l < st.nextLoan

/-- The top frame's last temporaries are `ws`, in order. -/
def TopTempsAre (st : MState) (ws : List Value) : Prop :=
  ∃ fr, st.env[st.env.size - 1]? = some fr ∧ ws.length ≤ fr.temps.size ∧
    fr.temps.toList.drop (fr.temps.size - ws.length) = ws

/-- The entry conditions a seam hands on (what `EvalAt` asks at a field's run, less what the term and hint give). -/
def SeamAt (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) : Prop :=
  Pre K ρ st ∧ RecTie K ρ st ∧ Rel K ρ φ π st s ∧ Strict.SGood K.dm K.Γ φ s ∧ StClean st ∧ ModeR st ∧
    0 < st.env.size

/-! ## The facts, one per seam -/

/-- **F2. `CtorHeadG`: the prefix** (MIXED; row Q01's prefix clause and E05 at the first field's entry). From the
constructor's entry, the checker's prefix (`ctorHead`: private copies only) keeps the entry conditions under an
extension, keeps Ω's frames and readings (`Kept`) and the goal's meaning; it finds the declaration the reference finds,
of a data type (no proof: the table reads the constructor as no proof, `flags = (false, false)`); the reference's
written parameters run (`runParams`, each on a copy), pass their test where typed, and the record known before the
fields is the one the checker's parameters mean (`CtorAlign` at field 0). -/
def CtorHeadG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (m : Nat) (typed : Bool) (ty : String) (c : Nat)
    (h : Hint) (pts as : List Term) (hint : Option Value) (st stF : MState) (s : SState) (b₀ : Nat) (d : IndDecl)
    (sol₀ : Array (Option Value)) (evs : Array Value) (stmtC want : Bool),
    SeamAt K ρ φ π st s → EvalClean K.Γ st (.ctor ty c h pts as) hint → HintBelow hint st.absTy.size →
    (Term.ctor ty c h pts as).valsOk (Strict.ValsP K ρ φ) → (Term.ctor ty c h pts as).absBelow st.absTy.size →
    K.D.flags (scopeOf s) (.ctor ty c h pts as) = (false, false) →
    (typed = false → (runT K ρ φ st.curTail (hintM K ρ hint) (.ctor ty c h pts as) s).isSome) →
    Runs (ctorHead m typed ty c h pts as hint) st b₀ (d, sol₀, evs, stmtC, want) stF →
    K.Γ.find? (·.name == ty) = some d ∧ d.sort ≠ 0 ∧ stmtC = false ∧
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (psM : List Sem) (s₁ : SState),
      Ext K ρ π st stF ρ' Δ' π' ∧ SeamAt { K with Δ := Δ' } ρ' φ π' stF s₁ ∧ Kept st stF ∧
      hintM { K with Δ := Δ' } ρ' stF.goal = hintM K ρ st.goal ∧
      stF.tailNext = st.tailNext ∧ stF.tailDecl = st.tailDecl ∧ TopTempsAre stF [] ∧
      runParams K ρ φ d 0 [] pts s = some (psM, s₁) ∧ (typed = true → pts.isEmpty ∨ paramsOk K.dm d psM) ∧
      CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) stF d sol₀ [] (ctorRecBefore K d ty pts psM (hintM K ρ hint))
        (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) []

/-- **F3. `CtorHintG`: a field's hint** (MIXED; row Q02: where present, a clean type below the counter). The private
computation of field `i`'s hint (`ctorHintRun`: `fieldTypeAt` binds the earlier fields WITHOUT their reading, so the
general statement cannot be applied inside it; this is its own statement) keeps the entry conditions and the
alignment under an extension, gives a clean hint below the counter, and the reference's run of the field at ITS hint
(`fieldHintR`) is its run at the checker's: where the checker hands the field its declared type, that type means the
reference's; where it hands none, the field reads no hint. -/
def CtorHintG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (m : Nat) (typed : Bool) (d : IndDecl)
    (sol : Array (Option Value)) (c i : Nat) (earlier : List Value) (a : Term) (st sH : MState) (s : SState) (bH : Nat)
    (fh : Option Value) (rh : Option Rec) (msol : List (Option Sem)) (mres : List Res),
    SeamAt K ρ φ π st s → CtorAlign K ρ (fun l => φ (π l)) st d sol earlier rh msol mres →
    a.valsOk (Strict.ValsP K ρ φ) → a.absBelow st.absTy.size →
    Runs (ctorHintRun m typed d sol c i earlier a) st bH fh sH →
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      Ext K ρ π st sH ρ' Δ' π' ∧ SeamAt { K with Δ := Δ' } ρ' φ π' sH s ∧ Kept st sH ∧
      hintM { K with Δ := Δ' } ρ' sH.goal = hintM K ρ st.goal ∧
      sH.tailNext = st.tailNext ∧ sH.tailDecl = st.tailDecl ∧ (∀ ws, TopTempsAre st ws → TopTempsAre sH ws) ∧
      CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) sH d sol earlier rh msol mres ∧
      HintBelow fh sH.absTy.size ∧ OptTyClean sH.absTy.size fh ∧
      -- RESTATED (lead81, RULING-81-CTOR's instance at an unchecked run): not where the checker hands no hint to an
      -- embedded `⋆` or sealed program, which the reference types BY its hint (`hintTested`): there the reference's run
      -- at the declared type is not its run at none (`⋆` at no hint fails), and the field's step comes from the
      -- embedded-value inversion and the constructor's own assumed success instead
      ((fh.isSome ∨ ∀ w, a = .val w → w.hintTested = false) →
        ∀ (tl : Bool) (s₀ : SState), runT K ρ φ tl (fieldHintR K d c i rh msol (mres.map (·.1)) a) a s₀ =
          runT { K with Δ := Δ' } ρ' φ tl (hintM { K with Δ := Δ' } ρ' fh) a s₀)

/-- **F4. `CtorSolG`: the parameters solved after a field** (MIXED). The checker's `ctorSolStep` (a decision:
`inferFrom`, then `unifyParams`) keeps the state, and, where field `i`'s value means the reference's result and its
returned type agrees with the result's, the alignment extends by the field: the reference solves from the result's
type (`unifyTyS`) exactly what the checker solves from the returned type. Its truth LEANS ON a wanted field run
returning its type where the reference's result solves a parameter (`demand wantFields`: an untyped run whose
parameters are neither written nor given by the hint wants every field's type, D88); row Q05 tests that at every
covered such run. Its other checker half (the state kept) is a decision's. -/
def CtorSolG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (ψ : Future) (m : Nat) (d : IndDecl) (c i : Nat) (FT : Term)
    (sol sol' : Array (Option Value)) (earlier : List Value) (w : Value) (T : Option Value) (rh : Option Rec)
    (msol : List (Option Sem)) (mres : List Res) (r : Res) (s₀ s₁ s₂ : MState) (b : Nat),
    fieldTerm d c i = some FT → earlier.length = i →
    CtorAlign K ρ ψ s₀ d sol earlier rh msol mres → s₀.absTy.size ≤ s₁.absTy.size → s₀.nextLoan ≤ s₁.nextLoan →
    meanV K ρ ψ r.2 w = r.1 →
    (∀ T₀, T = some T₀ → AgreeOwed K w → StrAgree K ρ T₀ r.2) →
    Runs (ctorSolStep m d.params.length FT T sol) s₁ b sol' s₂ →
    s₂ = s₁ ∧ CtorAlign K ρ ψ s₁ d sol' (earlier ++ [w]) rh (unifyTyS K.dm d.params.length FT r.2 msol) (mres ++ [r])

/-- **F5. `CtorTailG`: the value built** (MIXED; rows Q03 (a constructor of a declared data type with all its
parameters) and X08 at the constructor's exit (the invariant with the value in flight)). From the state where the
fields are the top temporaries (related to the reference's state after its fields), the checker's tail (typed: each
field's type against its declared type; the temporaries popped) gives the reference's result: the strict test of the
constructor's value at its record passes (typed: from the checker's checks; untyped: the reference's own success),
the checker's value means it, its type agrees, it holds no label, and the state with the value in flight in place of
the fields meets the entry conditions. -/
def CtorTailG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (m : Nat) (typed want : Bool) (ty : String) (c : Nat)
    (h : Hint) (d : IndDecl) (pts : List Term) (evs : Array Value) (sol : Array (Option Value)) (ws : List Value)
    (tys : List (Option Value)) (stE st' : MState) (sE : SState) (b : Nat) (v : Value) (T? : Option Value)
    (rh : Option Rec) (msol : List (Option Sem)) (mres : List Res),
    K.Γ.find? (·.name == ty) = some d → d.sort ≠ 0 →
    SeamAt K ρ φ π stE sE → CtorAlign K ρ (fun l => φ (π l)) stE d sol ws rh msol mres → TopTempsAre stE ws →
    (∀ (j : Nat) (w T : Value), ws[j]? = some w → tys[j]? = some (some T) → w.KindOf (some T)) →
    Runs (ctorTail m typed want ty c h d pts evs sol tys ws.length) stE b (v, T?) st' →
    (typed = false → (SM.strictS K.dm.read (ctorOut K.dm d c (mres.map (·.1))
      (rh <|> (if msol.all (·.isSome) then some (K.dm.recOf d (solved msol)) else none))) sE).isSome) →
    ∃ (res : Res) (sE' : SState),
      SM.strictS K.dm.read (ctorOut K.dm d c (mres.map (·.1))
        (rh <|> (if msol.all (·.isSome) then some (K.dm.recOf d (solved msol)) else none))) sE = some (res, sE') ∧
      meanV K ρ (fun l => φ (π l)) res.2 v = res.1 ∧ (∀ T, T? = some T → StrAgree K ρ T res.2) ∧
      res.2.label = none ∧ Pre K ρ (st'.withTempT v T?) ∧ Rel K ρ φ π (st'.withTempT v T?) sE' ∧ Kept stE st' ∧
      st'.goal = stE.goal

/-- **F6. `CtorFieldKindT`: at a typed constructor a borrow sits only at a field declared a borrow** (CHECKER alone;
row Q04). Its truth leans on the tail's check (`expectTy` of the field's returned type, a borrow type by the field's
kind, against its declared type) failing at a declared type that is no borrow type: a field term not written `&A`
never evaluates to a borrow type (no borrows inside data, D48). -/
def CtorFieldKindT : Prop :=
  ∀ (m : Nat) (want : Bool) (ty : String) (c : Nat) (h : Hint) (d : IndDecl) (pts : List Term) (evs : Array Value)
    (sol : Array (Option Value)) (ws : List Value) (tys : List (Option Value)) (stE st' : MState) (b : Nat)
    (v : Value) (T? : Option Value),
    TopTempsAre stE ws → tys.length = ws.length →
    (∀ (j : Nat) (w T : Value), ws[j]? = some w → tys[j]? = some (some T) → w.KindOf (some T)) →
    (∀ (j : Nat) (T : Option Value), tys[j]? = some T → T.isSome) →
    Runs (ctorTail m true want ty c h d pts evs sol tys ws.length) stE b (v, T?) st' →
    ∀ (j : Nat) (w : Value), ws[j]? = some w → w.isBorrow = true → fieldTermRef d c j = true


/-! ## The derivation (lead81, task 3 (d); docs/31 D420)

`stepCtor_unerased`: `EvalSimK` at a constructor the table reads as no proof, from the six facts and the induction
hypothesis at each field's run. Its pieces:
- `evalCore_ctor`: `evalCore` at a constructor is `evalCtor` (one fuel down);
- `RefFields`: the reference's field runs one by one, at the hints `runFields` hands them, without its label test;
- `runFields_of_ref` (L2): `runFields` from `RefFields` and the label test at each field;
- `ctorLoop_sim` (L1): along `CtorLoop`, the induction hypothesis at each field's run (at the checker's hint, which
  `CtorHintG` makes the reference's), the alignment extended by `CtorSolG`;
- `ctor_coreG`: `CoreSimK` at the constructor, from `CtorRunG`, `CtorHeadG`, L1, `CtorFieldKindT` (typed), L2,
  `CtorTailG`. -/

/-- `evalCore` at a constructor runs `evalCtor` one fuel down, from the same state (`tick` and the reads before the
match keep it). -/
theorem runs_evalCore_ctor {m : Nat} {typed : Bool} {ty : String} {c : Nat} {h : Hint} {pts as : List Term}
    {hint given : Option Value} {st st' : MState} {bh : Nat} {r : Value × Option Value}
    (hr : Runs (Ochr.evalCore (m + 1) typed (.ctor ty c h pts as) hint given) st bh r st') :
    ∃ b, Runs (Ochr.evalCtor m typed ty c h pts as hint) st b r st' := by
  unfold Ochr.evalCore at hr
  obtain ⟨b₁, hr⟩ := Machine.Runs.tick_bind hr
  obtain ⟨w, s₁, b₂, hw, hr⟩ := Runs.bind_inv (Machine.runs_get_bind.mp hr)
  obtain ⟨-, rfl⟩ := Machine.runs_wanted_inv hw
  exact ⟨_, hr⟩

/-- The reference's field runs from field `i` on, each at the hint `runFields` hands it, the parameters solved
from each result's type; without `runFields`'s label test (a field not declared a borrow takes no labelled value),
which `runFields_of_ref` adds back. -/
inductive RefFields (K : RunCtx) (ρ : Assignment) (φ : Future) (d : IndDecl) (c : Nat) (rh : Option Rec) :
    Nat → List (Option Sem) → List Sem → List Term → SState → List Res → List (Option Sem) → SState → Prop
  | nil {i : Nat} {msol : List (Option Sem)} {earlier : List Sem} {s : SState} :
      RefFields K ρ φ d c rh i msol earlier [] s [] msol s
  | cons {i : Nat} {msol msolF : List (Option Sem)} {earlier : List Sem} {a : Term} {as : List Term}
      {s s₁ sF : SState} {r : Res} {rs : List Res} {FT : Term} :
      fieldTerm d c i = some FT →
      runT K ρ φ false (fieldHintR K d c i rh msol earlier a) a s = some (r, s₁) →
      RefFields K ρ φ d c rh (i + 1) (unifyTyS K.dm d.params.length FT r.2 msol) (earlier ++ [r.1]) as s₁ rs msolF sF →
      RefFields K ρ φ d c rh i msol earlier (a :: as) s (r :: rs) msolF sF

/-- **L2**: `runFields` (at no statement position: a data constructor's fields) from the field runs and the label test
at each. -/
theorem runFields_of_ref {K : RunCtx} {ρ : Assignment} {φ : Future} {d : IndDecl} {c : Nat} {rh : Option Rec} :
    ∀ {i : Nat} {msol msolF : List (Option Sem)} {earlier : List Sem} {as : List Term} {s sF : SState} {rs : List Res},
    RefFields K ρ φ d c rh i msol earlier as s rs msolF sF →
    (∀ (j : Nat) (r : Res), rs[j]? = some r → r.2.label = none ∨ fieldTermRef d c (i + j) = true) →
    runFields K ρ φ false d c i rh msol earlier as s = some ((rs.map (·.1), msolF), sF) := by
  intro i msol msolF earlier as s sF rs hrf
  induction hrf with
  | nil => intro _; simp only [runFields]; rfl
  | @cons i msol msolF earlier a as s s₁ sF r rs FT hFT hr hrest ih =>
    intro hlab
    have hl0 := hlab 0 r rfl
    have ih' := ih fun j r' hj => by
      have := hlab (j + 1) r' (by simpa using hj)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    simp only [fieldHintR] at hr
    simp only [runFields, SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT]
    have hc : ¬ (r.2.label.isSome = true ∧ (!fieldTermRef d c i) = true) := by
      rintro ⟨h1, h2⟩
      rcases hl0 with h0 | h0
      · rw [h0] at h1; cases h1
      · simp only [Nat.add_zero] at h0; rw [h0] at h2; cases h2
    simp only [hFT] at hr
    split
    · rename_i a' s' heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans heq))
      rw [if_neg (by simpa using hc)]
      rw [ih']
      rfl
    · rename_i heq
      exact absurd (hr.symm.trans heq) (by simp)

/-- **F7. `EvalExitFlagsG`: a run of `eval` ends with the one-shot flags clear** (CHECKER alone; row Q07 at every
recorded run's exit): no tail position and no reading handed down are left over for the next sub-run of the run around
it (`evalAt` clears both on entry, and every sub-run that sets them is the one that consumes them). -/
def EvalExitFlagsG : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (st st' : MState) (bh : Nat)
    (r : Value × Option Value),
    Runs (Ochr.eval n typed t hint given) st bh r st' → st'.tailNext = false ∧ st'.tailDecl = none

/-- **F8. `CtorOldTyKeptM`: two more clauses of the typedness fact, by the function that ran** (CHECKER alone; RULING-81-L1,
docs/31 D390/D391's phrasing: `OldTyKeptM`'s kind; rows Q08 and Q09, gating, with Q08b/Q09b reporting a new unknown an
old entry names): the constructor's prefix (`ctorHead`) and a field's private hint computation (`ctorHintRun`) leave the
OLD entries of the table of unknowns' types as they are (a private copy's exit keeps the new entries and restores the
rest). Kept beside `OldTyKeptM` rather than inside it so that the spine's `Master.lean` is not rebuilt; to fold into it
at the merge. -/
def CtorOldTyKeptM : Prop :=
  (∀ (m : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term) (hint : Option Value),
    KeepsOldTy (ctorHead m typed ty c h pts as hint)) ∧
  (∀ (m : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat) (earlier : List Value)
    (a : Term), KeepsOldTy (ctorHintRun m typed d sol c i earlier a))

/-- **The two typedness clauses, DERIVED** (as `TypedKeptG`'s four derived clauses are: `keepsTyped_of_keepsOldTy`). -/
theorem ctorTypedKept_of (h : CtorOldTyKeptM) :
    (∀ (m : Nat) (typed : Bool) (ty : String) (c : Nat) (hh : Hint) (pts as : List Term) (hint : Option Value),
      KeepsTyped (ctorHead m typed ty c hh pts as hint)) ∧
    (∀ (m : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat) (earlier : List Value)
      (a : Term), KeepsTyped (ctorHintRun m typed d sol c i earlier a)) :=
  ⟨fun m typed ty c hh pts as hint => keepsTyped_of_keepsOldTy (h.1 m typed ty c hh pts as hint),
   fun m typed d sol c i earlier a => keepsTyped_of_keepsOldTy (h.2 m typed d sol c i earlier a)⟩

/-- **F9. `EvalKeepsTempsG`: a run of `eval` keeps the temporaries below it, in number, place, label and meaning**
(MIXED; RESTATED on RULING-82-F9, docs/31 D421; row Q11, gating: its checker shadow, the frame's count exact and each
temporary equal or rewritten only by a substitution the run RECORDED (`refs`/`etaRefs`/`neutrals`), the held label the
same). The last temporaries `ts` of the top frame at the run's start, meaning the results `rs` (each at its own type,
the label renamed), are at its end the last temporaries `ts'`, as many, meaning the same results under the run's
extension. Not equality: a [Split] on a place holding a neutral GENERALISES it through Ω, an earlier field's temporary
included (`TempsAttacks.G1` in `SweepProbes.lean`: `⌈Fz(σ0)⌉` becomes `σ1`, record `(⌈Fz(σ0)⌉, σ1)` in `neutrals`; first
stated by lead81 as equality up to `refs`/`etaRefs` records, FALSE there). Its truth LEANS ON:
- a run of `eval` pops what it pushes (the count), and a run that would end a borrow a temporary holds fails
  ([Access], D106: `TempsAttacks.B1`-`B4`, rejected inside the later field's run), so a held borrow keeps its label;
- a rewrite of Ω is a substitution the run records, and the assignment's clauses (`TypedAssignment.neutral`, `.refs`,
  `.eta`, in `Pre` at the end) give the new unknown the meaning of what it replaced, at the unknown's type;
- at a sealed program (its meaning is its run at the hint, D89), the type `x.2` the result is read at being the one
  the generalised unknown gets (at `G1`: `Nat` on both sides). -/
def EvalKeepsTempsG : Prop :=
  ∀ (K : RunCtx) (ρ ρ' : Assignment) (Δ' : Nat → TyS) (φ : Future) (π π' : Nat → Nat) (n : Nat) (typed : Bool)
    (t : Term) (hint given : Option Value) (st st' : MState) (bh : Nat) (r : Value × Option Value)
    (ts : List Value) (rs : List Res),
    Runs (Ochr.eval n typed t hint given) st bh r st' → Pre K ρ st → Ext K ρ π st st' ρ' Δ' π' →
    Pre { K with Δ := Δ' } ρ' (st'.withTempT r.1 r.2) → TopTempsAre st ts → ts.length = rs.length →
    (∀ (j : Nat) (w : Value) (x : Res), ts[j]? = some w → rs[j]? = some x →
      meanV K ρ (fun l => φ (π l)) x.2 w = x.1 ∧ x.2.label = (Value.heldLabel w).map π) →
    ∃ ts' : List Value, TopTempsAre st' ts' ∧ ts'.length = ts.length ∧
      ∀ (j : Nat) (w : Value) (x : Res), ts'[j]? = some w → rs[j]? = some x →
        meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) x.2 w = x.1 ∧ x.2.label = (Value.heldLabel w).map π'

/-- What every term of the fields satisfies at the constructor's entry (the parts of `EvalAt`'s entry conditions the
constructor's own give each field). -/
def FieldsOk (K : RunCtx) (ρ : Assignment) (φ : Future) (st : MState) (as : List Term) : Prop :=
  ∀ a ∈ as, a.valsOk (Strict.ValsP K ρ φ) ∧ a.absBelow st.absTy.size ∧ a.EmbTyped K ρ st ∧
    a.valsOk (EmbOk K.Γ) ∧ a.hasHolePrim = false

/-- A field of a data constructor is no statement position: `stmtArgIf` at `false` is the run itself. -/
theorem runs_stmtArgIf_false {m : Nat} {a : Term} {x : M (Value × Option Value)} {st st' : MState} {b : Nat}
    {r : Value × Option Value} (h : Runs (Ochr.stmtArgIf m false a x) st b r st') : Runs x st b r st' := by
  simpa [Ochr.stmtArgIf] using h

theorem grows_ctorHintRun (m : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat)
    (earlier : List Value) (a : Term) : GrowsM (ctorHintRun m typed d sol c i earlier a) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold ctorHintRun
    exact Machine.growsIn_bind (Machine.growsIn_argTakesHint _ _ _ _) fun b => by
      cases b
      · exact Machine.growsIn_pure _
      · exact (Machine.machineGrows m).fieldTypeAt d sol c i earlier

theorem grows_ctorSolStep (m np : Nat) (FT : Term) (T : Option Value) (sol : Array (Option Value)) :
    GrowsM (ctorSolStep m np FT T sol) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold ctorSolStep
    split
    · split
      · exact Machine.growsIn_bind (Machine.growsIn_inferFrom _ _) fun _ => Machine.growsIn_pure _
      · exact Machine.growsIn_pure _
    · exact Machine.growsIn_pure _

/-- **The field loop only grows the tables** (what aligns the table at each field's end, from its alignment at the
loop's end, `DecTab.back`). -/
theorem ctorLoop_grows {m : Nat} {typed wantFields : Bool} {d : IndDecl} {c : Nat} :
    ∀ {i : Nat} {sol solF : Array (Option Value)} {ws0 wsF : List Value} {tys tysF : List (Option Value)}
      {as : List Term} {st stF : MState},
    CtorLoop m typed false wantFields d c i sol ws0 tys as st solF wsF tysF stF → TablesGrow st stF := by
  intro i sol solF ws0 wsF tys tysF as st stF hl
  induction hl with
  | nil => exact TablesGrow.refl _
  | @cons i sol sol' solF ws0 wsF tys tysF a as st sH s₁ s₂ stF fh w T FT bH b₁ b₂ hFT hH hE hS hrest ih =>
    have g₁ : TablesGrow st sH := hH.grows (grows_ctorHintRun _ _ _ _ _ _ _ _)
    have g₂ : TablesGrow sH { sH with wantTy := wantFields } := ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl,
      Nat.le_refl _, Nat.le_refl _⟩
    have g₃ : TablesGrow { sH with wantTy := wantFields } s₁ :=
      (runs_stmtArgIf_false hE).grows (grows_eval _ _ _ _)
    have g₄ : TablesGrow s₁ s₂ := hS.grows (grows_ctorSolStep _ _ _ _ _)
    have g₅ : TablesGrow s₂ (s₂.withTempT w T) := ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _,
      Nat.le_refl _⟩
    exact g₁.trans (g₂.trans (g₃.trans (g₄.trans (g₅.trans ih))))

/-! ## The loop's carried clauses (lead82, RULING-82-F9): the returned values for the alignment, the stack for the
meanings -/

/-- The earlier fields AS THE STACK HOLDS THEM: the top frame's last temporaries `ts`, as many as the results `mres`,
each meaning its result at the result's type, its label renamed by `π` (a later field's run may rewrite them by a
recorded substitution, `EvalKeepsTempsG`; the value is built from these, `ctorTail`'s `topTemps`). -/
def StackOk (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (ts : List Value)
    (mres : List Res) : Prop :=
  TopTempsAre st ts ∧ ts.length = mres.length ∧
  ∀ (j : Nat) (w : Value) (x : Res), ts[j]? = some w → mres[j]? = some x →
    meanV K ρ (fun l => φ (π l)) x.2 w = x.1 ∧ x.2.label = (Value.heldLabel w).map π

/-- The values the field runs RETURNED (`evalCtor`'s `ws0`, what each hint is computed from) name only the state's
unknowns and loans: they need not be in Ω any more (a later run may have rewritten their temporaries), so their
alignment moves across an extension by this bound, carried. -/
def EarlierBound (st : MState) (ws : List Value) : Prop :=
  ∀ w ∈ ws, (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l = true → l < st.nextLoan)

theorem EarlierBound.mono {st st' : MState} {ws : List Value} (h : EarlierBound st ws)
    (ha : st.absTy.size ≤ st'.absTy.size) (hl : st.nextLoan ≤ st'.nextLoan) : EarlierBound st' ws :=
  fun w hw => ⟨fun σ hσ => Nat.lt_of_lt_of_le ((h w hw).1 σ hσ) ha, fun l h' => Nat.lt_of_lt_of_le ((h w hw).2 l h') hl⟩

/-- A value among the top frame's last temporaries is a value of Ω. -/
theorem mem_values_of_topTemps {st : MState} {ts : List Value} {w : Value} (ht : TopTempsAre st ts) (hw : w ∈ ts) :
    w ∈ Env.values st.env := by
  obtain ⟨fr, hfr, -, hdrop⟩ := ht
  have hw' : w ∈ fr.temps.toList := by rw [← hdrop] at hw; exact List.mem_of_mem_drop hw
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hw'
  have hget : fr.temps[i]? = some w := by
    rw [Array.getElem?_eq_getElem (by simpa using hi)]; simpa using hiw
  unfold Env.values
  refine List.mem_map.mpr ⟨.temp (st.env.size - 1) i, temp_mem_allPos _ _ _ fr w hfr hget, ?_⟩
  rw [valAt_temp_eq, hfr]; simp [hget]

/-- What the invariant says of a value of Ω: its unknowns are below the counter, its loans and the label of the borrow
it is below the label counter. -/
theorem bounds_of_values {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) {w : Value}
    (hw : w ∈ Env.values st.env) :
    (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l = true → l < st.nextLoan) ∧
    (∀ l, Value.heldLabel w = some l → l < st.nextLoan) := by
  have hwn : w ∈ Env.values st.norm.env := by
    show w ∈ Env.values st.env.erase; rw [values_erase]; exact hw
  refine ⟨fun σ hσ => hp.inv.wf6.1 σ (.val w hwn hσ), fun l hl => hp.labels l ⟨w, hw, ?_⟩, fun l hl => hp.labels l ⟨w, hw, ?_⟩⟩
  · exact Value.anyAtom_mono (fun a ha => by simp [ha]) w hl
  · cases w <;> simp [Value.heldLabel] at hl
    subst hl; simp [Value.anyAtom]

/-- A value's meaning moves across an extension when it names only the old unknowns and loans. -/
theorem meanV_of_ext {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} (he : Ext K ρ π st st' ρ' Δ' π') (hK : ∀ n, (K.C.global n).2.label = none) {w : Value}
    (hσ : ∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) (hl : ∀ l, w.hasLoanM l = true → l < st.nextLoan)
    (R : TyS) : meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) R w = meanV K ρ (fun l => φ (π l)) R w := by
  rw [meanV_congr { K with Δ := Δ' } ρ' (fun l => φ (π' l)) (fun l => φ (π l)) R w hK
    (fun l h => by simp only [he.ren l (hl l h)])]
  exact (meanV_congrA K Δ' ρ ρ' (fun l => φ (π l)) w R fun σ h =>
    let ⟨a, b⟩ := he.agree σ (hσ σ h); ⟨a.symm, b.symm⟩).symm

/-- **L1. Along `CtorLoop`**: the induction hypothesis at each field's run, at the checker's hint, which `CtorHintG`
makes the reference's (outside the excluded case, D419: an embedded `⋆` or sealed program handed no hint at an
untyped run); the alignment extended by `CtorSolG`; the reference's field runs (`RefFields`) at the constructor's own
context `K, ρ₀` (by `runT_congrA`: the fields name only the entry's unknowns). -/
theorem ctorLoop_sim (hH : CtorHintG) (hSo : CtorSolG) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG)
    (hTK : TypedKeptG) (hOT : CtorOldTyKeptM) {K : RunCtx} {φ : Future} {m : Nat}
    (ih : IH K φ (m + 1)) {ρ₀ : Assignment} {π₀ : Nat → Nat} {st₀ : MState} {typed wantFields : Bool}
    {d : IndDecl} {c : Nat} :
    ∀ {i : Nat} {sol solF : Array (Option Value)} {ws0 wsF : List Value} {tys tysF : List (Option Value)}
      {as : List Term} {st stF : MState},
    CtorLoop m typed false wantFields d c i sol ws0 tys as st solF wsF tysF stF →
    ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (s : SState) (rh : Option Rec) (msol : List (Option Sem))
      (mres : List Res),
    ws0.length = i → tys.length = i → UcEntry K typed st → DecTab K.D stF →
    Ext K ρ₀ π₀ st₀ st ρ Δ π → SeamAt { K with Δ := Δ } ρ φ π st s → st.tailNext = false → st.tailDecl = none →
    CtorAlign { K with Δ := Δ } ρ (fun l => φ (π l)) st d sol ws0 rh msol mres → TopTempsAre st ws0 →
    (∀ (j : Nat) (w T : Value), ws0[j]? = some w → tys[j]? = some (some T) → w.KindOf (some T)) →
    (typed = true → ∀ (j : Nat) (T : Option Value), tys[j]? = some T → T.isSome) →
    FieldsOk K ρ₀ φ st₀ as → (∀ a ∈ as, a.EmbTyped { K with Δ := Δ } ρ st) →
    (typed = false → ∀ a ∈ as, ∀ w, a = .val w → w.hintTested = false) →
    (typed = false → (runFields K ρ₀ φ false d c i rh msol (mres.map (·.1)) as s).isSome) →
    ∃ (ΔF : Nat → TyS) (ρF : Assignment) (πF : Nat → Nat) (rs : List Res) (msolF : List (Option Sem)) (sF : SState),
      RefFields K ρ₀ φ d c rh i msol (mres.map (·.1)) as s rs msolF sF ∧
      Ext K ρ₀ π₀ st₀ stF ρF ΔF πF ∧ SeamAt { K with Δ := ΔF } ρF φ πF stF sF ∧ stF.tailNext = false ∧
      stF.tailDecl = none ∧ CtorAlign { K with Δ := ΔF } ρF (fun l => φ (πF l)) stF d solF wsF rh msolF (mres ++ rs) ∧
      TopTempsAre stF wsF ∧ Kept st stF ∧ hintM { K with Δ := ΔF } ρF stF.goal = hintM { K with Δ := Δ } ρ st.goal ∧
      (∀ (j : Nat) (w T : Value), wsF[j]? = some w → tysF[j]? = some (some T) → w.KindOf (some T)) ∧
      (typed = true → ∀ (j : Nat) (T : Option Value), tysF[j]? = some T → T.isSome) ∧
      tysF.length = wsF.length ∧ wsF.length = i + as.length ∧ rs.length = as.length ∧
      (∀ (j : Nat) (r : Res), rs[j]? = some r → ∀ w, wsF[i + j]? = some w → r.2.label = (Value.heldLabel w).map πF) := by
  intro i sol solF ws0 wsF tys tysF as st stF hl
  induction hl with
  | nil =>
    intro Δ ρ π s rh msol mres hw ht hue hD he hseam htn htd hal htt hkind htyT hfo het hexcl hok
    refine ⟨Δ, ρ, π, [], msol, s, .nil, he, hseam, htn, htd, by simpa using hal, htt, Kept.rfl' _, rfl, hkind, htyT,
      by rw [hw, ht], by simp [hw], rfl, fun j r hj => by simp at hj⟩
  | @cons i sol sol' solF ws0 wsF tys tysF a as st sH s₁ s₂ stF fh w T FT bH b₁ b₂ hFT hHr hE hS hrest ihL =>
    intro Δ ρ π s rh msol mres hw ht hue hD he hseam htn htd hal htt hkind htyT hfo het hexcl hok
    -- the field's entry conditions at the constructor's entry context, narrowed from `FieldsOk`
    obtain ⟨hvA, habA, -, hembA, hnhA⟩ := hfo a (List.mem_cons_self ..)
    have hfoR : FieldsOk K ρ₀ φ st₀ as := fun a' ha' => hfo a' (List.mem_cons_of_mem _ ha')
    -- (1) the hint, `CtorHintG`: under an extension, the entry conditions, the alignment, a clean hint
    obtain ⟨ρH, ΔH, πH, heH, hseamH, hkeptH, hgoalH, htnH, htdH, httH, halH, hhbH, hgcH, heqH⟩ :=
      hH { K with Δ := Δ } ρ φ π m typed d sol c i ws0 a st sH s bH fh rh msol mres hseam hal
        (valsCongrA K Δ ρ₀ ρ φ a (fun σ hσ => let ⟨e1, e2⟩ := he.agree σ (habA σ hσ); ⟨e1.symm, e2.symm⟩) hvA)
        (absBelow_mono habA he.abs) hHr
    -- (2) the induction hypothesis at the field's run, from `s₀` (the hint's exit with the flag `demand` writes)
    have hE' := runs_stmtArgIf_false hE
    have hk₀ : Kern sH { sH with wantTy := wantFields } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have heAll : Ext K ρ₀ π₀ st₀ sH ρH ΔH πH := he.trans heH
    have hagA : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔH ρ₀ ρH σ := fun σ hσ => by
      obtain ⟨e1, e2⟩ := heAll.agree σ (habA σ hσ)
      exact ⟨e1.symm, e2.symm⟩
    have g₅ : TablesGrow s₂ (s₂.withTempT w T) :=
      ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
    have hDs₁ : DecTab K.D s₁ :=
      hD.back ((hS.grows (grows_ctorSolStep _ _ _ _ _)).trans (g₅.trans (ctorLoop_grows hrest)))
    have hokA : typed = false → (runT { K with Δ := ΔH } ρH φ { sH with wantTy := wantFields }.tailNext
        (hintM { K with Δ := ΔH } ρH fh) a s).isSome := by
      sorry -- from `hok`: `runFields`' first field succeeds at `fieldHintR` (a `runFields_cons` inversion, as in
            -- `refFields_labels`), moved to `{K with Δ}`/`ρ` by `runT_congrA` (`hagA` at `ρ`), then `heqH` (its guard by
            -- `hexcl` where untyped and no hint)
    have hembA' : a.EmbTyped { K with Δ := ΔH } ρH { sH with wantTy := wantFields } :=
      sorry -- `(ctorTypedKept_of hOT).2` across the hint's run (`Pre` at both ends: `hseam.1`, `hseamH.1`) from
            -- `het a`, then `of_absTy rfl`
    obtain ⟨hOut, hKeptA, hKindA⟩ := (ih m (by omega) ΔH ρH).1 K.uc a { sH with wantTy := wantFields } s₁ typed fh
      w T s πH (hue.mono (Nat.le_of_eq hkeptH.size.symm)) (hseamH.2.2.2.2.2.1.of_modeEq ⟨rfl, rfl, rfl, rfl⟩) (fun _ => htnH.trans htn)
      hseamH.2.2.2.2.2.2 (.inl (htdH.trans htd)) (hseamH.1.of_kern hk₀) (hseamH.2.1.of_kern hk₀)
      (hseamH.2.2.1.of_kern hk₀) hseamH.2.2.2.1 (valsCongrA K ΔH ρ₀ ρH φ a hagA hvA)
      (absBelow_mono habA heAll.abs) hembA' hhbH ⟨hseamH.2.2.2.2.1.of_kern hk₀, hembA, hgcH⟩ hnhA hokA hDs₁ none
      (optTyClean_none _) b₁ hE'
    sorry

/-- G1 (the reference's `.ctor` clause, inverted at a data declaration the table reads as no proof). -/
theorem runT_ctor_inv {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {hintT : TyS} {ty : String} {c : Nat}
    {h : Hint} {pts as : List Term} {d : IndDecl} {s s' : SState} {res : Res}
    (hfl : K.D.flags (scopeOf s) (.ctor ty c h pts as) = (false, false)) (hfind : K.Γ.find? (·.name == ty) = some d)
    (hsort : d.sort ≠ 0) (hx : runT K ρ φ tl hintT (.ctor ty c h pts as) s = some (res, s')) :
    ∃ (psM : List Sem) (s₁ : SState) (fs : List Sem) (msolF : List (Option Sem)) (s₂ : SState),
      runParams K ρ φ d 0 [] pts s = some (psM, s₁) ∧
      runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM hintT)
        (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁ = some ((fs, msolF), s₂) ∧
      (pts.isEmpty ∨ paramsOk K.dm d psM) ∧
      SM.strictS K.dm.read (ctorOut K.dm d c fs ((ctorRecBefore K d ty pts psM hintT) <|>
        (if msolF.all (·.isSome) then some (K.dm.recOf d (solved msolF)) else none))) s₂ = some (res, s') := by
  sorry

/-- G2 (the reference's `.ctor` clause, assembled). -/
theorem runT_ctor_of {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {hintT : TyS} {ty : String} {c : Nat}
    {h : Hint} {pts as : List Term} {d : IndDecl} {s s₁ s₂ s₃ : SState} {psM fs : List Sem}
    {msolF : List (Option Sem)} {res : Res}
    (hfl : K.D.flags (scopeOf s) (.ctor ty c h pts as) = (false, false)) (hfind : K.Γ.find? (·.name == ty) = some d)
    (hsort : d.sort ≠ 0) (hp : runParams K ρ φ d 0 [] pts s = some (psM, s₁))
    (hf : runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM hintT)
        (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁ = some ((fs, msolF), s₂))
    (hok : pts.isEmpty ∨ paramsOk K.dm d psM)
    (hst : SM.strictS K.dm.read (ctorOut K.dm d c fs ((ctorRecBefore K d ty pts psM hintT) <|>
        (if msolF.all (·.isSome) then some (K.dm.recOf d (solved msolF)) else none))) s₂ = some (res, s₃)) :
    runT K ρ φ tl hintT (.ctor ty c h pts as) s = some (res, s₃) := by
  sorry

/-- G3 (what the constructor's entry conditions give its fields). -/
theorem fieldsOk_of_ctor {K : RunCtx} {ρ : Assignment} {φ : Future} {st : MState} {ty : String} {c : Nat} {h : Hint}
    {pts as : List Term} {hint : Option Value}
    (hv : (Term.ctor ty c h pts as).valsOk (Strict.ValsP K ρ φ)) (hab : (Term.ctor ty c h pts as).absBelow st.absTy.size)
    (het : (Term.ctor ty c h pts as).EmbTyped K ρ st) (hec : EvalClean K.Γ st (.ctor ty c h pts as) hint)
    (hnh : (Term.ctor ty c h pts as).hasHolePrim = false) : FieldsOk K ρ φ st as := by
  sorry

/-- G4 (the tail only grows the tables, so the table aligned at its end is aligned at its start). -/
theorem decTab_ctorTail {D : Decisions} {m : Nat} {typed want : Bool} {ty : String} {c : Nat} {h : Hint} {d : IndDecl}
    {pts : List Term} {evs : Array Value} {sol : Array (Option Value)} {tys : List (Option Value)} {k : Nat}
    {stE st' : MState} {b : Nat} {r : Value × Option Value}
    (hD : DecTab D st') (ht : Runs (ctorTail m typed want ty c h d pts evs sol tys k) stE b r st') : DecTab D stE := by
  sorry

/-- The label test passes at every field of a `runFields` that succeeds. -/
theorem refFields_labels {K : RunCtx} {ρ : Assignment} {φ : Future} {d : IndDecl} {c : Nat} {rh : Option Rec}
    {i : Nat} {msol msolF : List (Option Sem)} {earlier : List Sem} {as : List Term} {s sF : SState} {rs : List Res}
    (hrf : RefFields K ρ φ d c rh i msol earlier as s rs msolF sF)
    (hok : (runFields K ρ φ false d c i rh msol earlier as s).isSome) :
    ∀ (j : Nat) (r : Res), rs[j]? = some r → r.2.label = none ∨ fieldTermRef d c (i + j) = true := by
  induction hrf with
  | nil => intro j r hj; simp at hj
  | @cons i msol msolF earlier a as s s₁ sF r rs FT hFT hr hrest ih =>
    simp only [fieldHintR, hFT] at hr
    simp only [runFields, SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT] at hok
    split at hok
    · rename_i a' s' heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans heq))
      by_cases hc : (r.2.label.isSome && !fieldTermRef d c i) = true
      · rw [if_pos hc] at hok; cases hok
      · rw [if_neg hc] at hok
        have ih' := ih (by
          revert hok
          generalize runFields K ρ φ false d c (i + 1) rh _ _ as s₁ = o
          intro hok; cases o <;> simp_all)
        intro j r' hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          cases hl : r.2.label with
          | none => exact .inl rfl
          | some l =>
            right; rw [hl] at hc
            cases hf : fieldTermRef d c i
            · rw [hf] at hc; exact absurd rfl hc
            · simpa using hf
        | succ j =>
          have := ih' j r' (by simpa using hj)
          rwa [show i + (j + 1) = i + 1 + j by omega]
    · cases hok

/-- G5 (L2 at an untyped run: the reference's own success passes every label test, so `runFields` is the field runs). -/
theorem runFields_of_ref' {K : RunCtx} {ρ : Assignment} {φ : Future} {d : IndDecl} {c : Nat} {rh : Option Rec}
    {i : Nat} {msol msolF : List (Option Sem)} {earlier : List Sem} {as : List Term} {s sF : SState} {rs : List Res}
    (hrf : RefFields K ρ φ d c rh i msol earlier as s rs msolF sF)
    (hok : (runFields K ρ φ false d c i rh msol earlier as s).isSome) :
    runFields K ρ φ false d c i rh msol earlier as s = some ((rs.map (·.1), msolF), sF) :=
  runFields_of_ref hrf (refFields_labels hrf hok)

/-- G6 (the tail only grows the counters) and G7 (its value is the constructor of the fields). -/
theorem ctorTail_grows {m : Nat} {typed want : Bool} {ty : String} {c : Nat} {h : Hint} {d : IndDecl}
    {pts : List Term} {evs : Array Value} {sol : Array (Option Value)} {tys : List (Option Value)} {k : Nat}
    {stE st' : MState} {b : Nat} {v : Value} {T? : Option Value}
    (ht : Runs (ctorTail m typed want ty c h d pts evs sol tys k) stE b (v, T?) st') :
    stE.absTy.size ≤ st'.absTy.size ∧ stE.nextLoan ≤ st'.nextLoan ∧ ∃ ps ws, v = .ind ty c h ps ws := by
  sorry

set_option maxHeartbeats 1000000 in
/-- **The constructor's core** (`CoreSimK` at `.ctor`, unerased: the table's flags `(false, false)`), from F1 to F7 and
the induction hypothesis, outside the excluded case of D419. -/
theorem ctor_coreG (hR : CtorRunG) (hHd : CtorHeadG) (hH : CtorHintG) (hSo : CtorSolG) (hT : CtorTailG)
    (hFK : CtorFieldKindT) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG) (hTK : TypedKeptG) (hOT : CtorOldTyKeptM)
    {K : RunCtx} {φ : Future} {ρ : Assignment}
    {m : Nat} {ty : String} {c : Nat} {h : Hint} {pts as : List Term} (ih : IH K φ (m + 1)) :
    CoreSimK K ρ φ (m + 1) (.ctor ty c h pts as)
      (fun st => 0 < st.env.size ∧ ∀ w, Term.val w ∈ as → w.hintTested = false) := by
  intro st st' typed hint v T? s π hue hP hTY hm hctl htn htd hcd hp hrt hr hS hv hab het hhb hec hnh hfl hok hD given
    hgc bh hrun
  obtain ⟨b, hctor⟩ := runs_evalCore_ctor hrun
  cases m with
  | zero =>
    exfalso; obtain ⟨L, left, log, hc⟩ := hctor
    unfold Ochr.evalCtor at hc; simp only [runMachineL_exhausted] at hc; cases hc
  | succ m =>
  obtain ⟨d, sol₀, solF, evs, stmtC, want, stF, stE, ws, tys, b₀, b₁, hhead, hloop, htail⟩ :=
    hR m typed ty c h pts as hint st st' b v T? hctor
  obtain ⟨hfind, hsort, rfl, ρ₁, Δ₁, π₁, psM, s₁, he₁, hseam₁, hkept₁, hgoal₁, htn₁, htd₁, htt₁, hpar, hpok, halign₁⟩ :=
    hHd K ρ φ π m typed ty c h pts as hint st stF s b₀ d sol₀ evs stmtC want
      ⟨hp, hrt, hr, hS, hec.clean, hm, hP.1⟩ hec hhb hv hab hfl hok hhead
  -- the reference's fields, from its own success where untyped
  have hokF : typed = false → (runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM (hintM K ρ hint))
      (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁).isSome := by
    intro ht
    obtain ⟨⟨res, s'⟩, hx⟩ := Option.isSome_iff_exists.mp (hok ht)
    obtain ⟨psM', s₁', fs, msolF, s₂, hp', hf', -, -⟩ := runT_ctor_inv hfl hfind hsort hx
    rw [hpar] at hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
    rw [hf']; rfl
  obtain ⟨ΔF, ρF, πF, rs, msolF, sF, href, heF, hseamF, htnF, htdF, halignF, httF, hkeptL, hgoalL, hkindF, htyF,
      hlenT, hlenW, hlenR, hlabF⟩ :=
    ctorLoop_sim hH hSo hEF hTT hTK hOT (fun k hk => ih k (by omega)) hloop Δ₁ ρ₁ π₁ s₁ _ _ [] rfl rfl
      (hue.mono (Nat.le_of_eq hkept₁.size.symm)) (decTab_ctorTail hD htail) he₁ hseam₁ (htn₁.trans htn) (htd₁.trans htd) halign₁
      htt₁ (fun j w T hj => by simp at hj) (fun _ j T hj => by simp at hj) (fieldsOk_of_ctor hv hab het hec hnh)
      (fun a ha => (ctorTypedKept_of hOT).1 m typed ty c h pts as hint K ρ π st stF b₀ _ ρ₁ Δ₁ π₁ a none none hp hhead
        he₁ (sorry /- `Pre` at the prefix's exit: `hseam₁.1` -/) (het.sub (sorry /- the field's unknowns are the
        constructor's -/)))
      (fun _ a ha w e => hP.2 w (e ▸ ha)) hokF
  have htail' : Runs (ctorTail m typed want ty c h d pts evs solF tys ws.length) stE b₁ (v, T?) st' := by
    rw [hlenW, Nat.zero_add]; exact htail
  -- the reference's fields as `runFields`: untyped by its own success; typed by the label test, `CtorFieldKindT`
  have hrunF : runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM (hintM K ρ hint))
      (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁ =
      some ((rs.map (·.1), msolF), sF) := by
    cases typed with
    | false => exact runFields_of_ref' href (hokF rfl)
    | true =>
      refine runFields_of_ref href fun j r hj => ?_
      have hjr : j < rs.length := by
        rcases Nat.lt_or_ge j rs.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hj; cases hj
      obtain ⟨w, hw⟩ : ∃ w, ws[j]? = some w := ⟨ws[j]'(by omega), List.getElem?_eq_getElem _⟩
      have hl := hlabF j r hj w (by simpa using hw)
      cases hb : w.isBorrow
      · left
        have hh : Value.heldLabel w = none := by
          cases w <;> first | rfl | (simp [Value.isBorrow] at hb)
        rw [hl, hh]; rfl
      · right
        rw [Nat.zero_add]
        exact hFK m want ty c h d pts evs solF ws tys stE st' b₁ v T? httF hlenT hkindF (htyF rfl) htail' j w hw hb
  obtain ⟨hgr₁, hgr₂, ps, ws', rfl⟩ := ctorTail_grows htail'
  -- the reference's last step, where untyped, from its own success
  have hinv : typed = false → (pts.isEmpty ∨ paramsOk K.dm d psM) ∧
      (SM.strictS K.dm.read (ctorOut K.dm d c (rs.map (·.1)) ((ctorRecBefore K d ty pts psM (hintM K ρ hint)) <|>
        (if msolF.all (·.isSome) then some (K.dm.recOf d (solved msolF)) else none))) sF).isSome := by
    intro ht
    obtain ⟨⟨res, s'⟩, hx⟩ := Option.isSome_iff_exists.mp (hok ht)
    obtain ⟨psM', s₁', fs, msolF', s₂, hp', hf', hpo, hst'⟩ := runT_ctor_inv hfl hfind hsort hx
    rw [hpar] at hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
    rw [hrunF] at hf'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
    exact ⟨hpo, by rw [hst']; rfl⟩
  obtain ⟨res, sE', hst, hmean, hagr, hlabv, hpreE, hrelE, hkeptT, hgoalT⟩ :=
    hT { K with Δ := ΔF } ρF φ πF m typed want ty c h d pts evs solF ws tys stE _ sF b₁ _ T? _ msolF ([] ++ rs)
      hfind hsort hseamF halignF httF hkindF htail' (fun ht => by simpa using (hinv ht).2)
  have hpok' : pts.isEmpty ∨ paramsOk K.dm d psM := by
    cases typed with
    | true => exact hpok rfl
    | false => exact (hinv rfl).1
  have hx : runT K ρ φ st.curTail (hintM K ρ hint) (.ctor ty c h pts as) s = some (res, sE') :=
    runT_ctor_of hfl hfind hsort hpar hrunF hpok' (by simpa using hst)
  have heT : Ext { K with Δ := ΔF } ρF πF stE st' ρF ΔF πF := ⟨hgr₁, hgr₂, fun σ _ => ⟨rfl, rfl⟩, fun l _ => rfl⟩
  refine ⟨⟨ρF, ΔF, πF, res, sE', heF.trans heT, hx, hmean, fun T hT _ => hagr T hT, ?_, hpreE, hrelE, ?_⟩,
    hkept₁.trans (hkeptL.trans hkeptT), Value.KindOf.of_notBorrow (fun l c' e => by cases e)⟩
  · rw [hlabv]; rfl
  · rw [hgoalT, hgoalL, hgoal₁]

/-- **The step for a constructor application, unerased** (`StepCtor` at a constructor the table reads as neither `.any`
nor a proof, whose fields embed no `⋆` or sealed program: D419's excluded case aside). ASSUMES the seven facts F1 to
F7 and the induction hypothesis. -/
theorem stepCtor_unerased (hR : CtorRunG) (hHd : CtorHeadG) (hH : CtorHintG) (hSo : CtorSolG) (hT : CtorTailG)
    (hFK : CtorFieldKindT) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG) (hTK : TypedKeptG) (hOT : CtorOldTyKeptM)
    {K : RunCtx} {φ : Future} :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (ty : String) (c : Nat) (h : Hint) (pts as : List Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.ctor ty c h pts as)
        (fun st => 0 < st.env.size ∧ (∀ w, Term.val w ∈ as → w.hintTested = false) ∧
          K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as)).isProof = false) := by
  intro n ih Δ ρ ty c h pts as
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh hr
    exact absurd hr (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.ctor ty c h pts as)
      (fun st => 0 < st.env.size ∧ (∀ w, Term.val w ∈ as → w.hintTested = false) ∧
        K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => ctor_coreG (K := { K with Δ := Δ }) hR hHd hH hSo hT hFK hEF hTT hTK hOT
      (fun k hk Δ' ρ' => ih k (by omega) Δ' ρ') st st' typed hint v T? s π hue ⟨hP.1, hP.2.1⟩
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1, ha.2.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2.2) hc'

end Ochr.Meaning.Steps.Form.Master
