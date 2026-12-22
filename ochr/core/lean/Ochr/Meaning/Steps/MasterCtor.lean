import Ochr.Meaning.Steps.MasterSucc
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
import Ochr.Meaning.Steps.MasterKind
import Ochr.Meaning.Steps.MatchModel
import Ochr.Meaning.Steps.Machine.Temps.Kept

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

**Status (lead82, docs/31 D422):** `stepCtor_unerased` has no `sorry` beneath it. It assumes F1 to F9 (F8 is
`OldTyKeptM`'s two constructor clauses, in `Master.lean`), `EvalTypedTyG`, `TypedKeptG`, `MachineClean` and the
context's goodness (`Strict.FundCtx`); their statuses are in OPEN.md, section 11.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The checker's seams, as `M` programs that are `evalCtor`'s own lines -/

-- Seams 1 and 2 (`ctorHead`, `ctorHintRun`) are in `Master.lean`, beside `OldTyKeptM`, whose two clauses about them
-- were `CtorOldTyKeptM` here until the landing (lead82).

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
    -- D164 (the checker's line, merged by mc5): with none written, a solved parameter that is a borrow type is an
    -- internal error before anything built from `sol` is returned
    if pts.isEmpty then
      if let some p := ps.find? (· matches .tRef _) then
        err s!"INTERNAL [Ctor] the parameter {p} of {ty}, solved for {h.name} from its fields' types or the type the context requires, is a borrow type (D164: the core tests its own doors; no borrows inside data; please report)"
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
    (Term.ctor ty c h pts as).valsOk (Strict.ValsE K ρ φ) → (Term.ctor ty c h pts as).absBelow st.absTy.size →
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
        (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] ∧
      -- the twelfth change (lead89, per-fact: the parameters' runs may refine): the head's clause
      TempsMean K ρ φ π st stF ρ' Δ' π'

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
    a.valsOk (Strict.ValsE K ρ φ) → a.absBelow st.absTy.size →
    Runs (ctorHintRun m typed d sol c i earlier a) st bH fh sH →
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      Ext K ρ π st sH ρ' Δ' π' ∧ SeamAt { K with Δ := Δ' } ρ' φ π' sH s ∧ Kept st sH ∧
      hintM { K with Δ := Δ' } ρ' sH.goal = hintM K ρ st.goal ∧
      sH.tailNext = st.tailNext ∧ sH.tailDecl = st.tailDecl ∧ (∀ ws, TopTempsAre st ws → TopTempsAre sH ws) ∧
      CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) sH d sol earlier rh msol mres ∧
      HintBelow fh sH.absTy.size ∧ OptTyClean sH.absTy.size fh ∧
      -- RESTATED (lead81, RULING-81-CTOR's instance at an unchecked run; AGAIN by lead85, the general statement's
      -- eleventh change, docs/31 D427): not at the OPEN case, an unchecked field handed no hint at a form the reference
      -- hints (`Term.hintOpen`), which the induction hypothesis's open case covers at the reference's own hint. As
      -- restated by lead81 it excluded only an embedded `⋆` or sealed program, and was FALSE at an embedded `⊥` (typed by
      -- the hint: the two runs differ in the result's type; no covered run)
      (¬ (typed = false ∧ fh = none ∧ a.hintOpen K.Γ = true) →
        ∀ (tl : Bool) (s₀ : SState), runT K ρ φ tl (fieldHintR K d c i rh msol (mres.map (·.1)) a) a s₀ =
          runT { K with Δ := Δ' } ρ' φ tl (hintM { K with Δ := Δ' } ρ' fh) a s₀) ∧
      -- the twelfth change (lead89, per-fact: the hint's reading may refine): the hint's clause
      TempsMean K ρ φ π st sH ρ' Δ' π'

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
the fields meets the entry conditions. RESTATED by lead120 (17 December; `OPEN.md` row 155, lead119's attack): every field
as the stack holds it holds no loan and no mark (`Machine.LF`): without it `Rel.sites` failed at a field holding a site
of a live borrow (the tail moves it under a `.field` step while the reference's `lent` is unchanged); `ctor_coreG`
supplies it from the loop's carried clause (`StackOk`'s `WaitOk`, from `EvalRetLFG` at each field's run). -/
def CtorTailG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (m : Nat) (typed want : Bool) (ty : String) (c : Nat)
    (h : Hint) (d : IndDecl) (pts : List Term) (evs : Array Value) (sol : Array (Option Value)) (ws : List Value)
    (tys : List (Option Value)) (stE st' : MState) (sE : SState) (b : Nat) (v : Value) (T? : Option Value)
    (rh : Option Rec) (msol : List (Option Sem)) (mres : List Res),
    K.Γ.find? (·.name == ty) = some d → d.sort ≠ 0 →
    SeamAt K ρ φ π stE sE → CtorAlign K ρ (fun l => φ (π l)) stE d sol ws rh msol mres → TopTempsAre stE ws →
    (∀ (j : Nat) (w T : Value), ws[j]? = some w → tys[j]? = some (some T) → w.KindOf (some T)) →
    (∀ w ∈ ws, Machine.LF w) →
    Runs (ctorTail m typed want ty c h d pts evs sol tys ws.length) stE b (v, T?) st' →
    (typed = false → (SM.strictS K.dm.read (ctorOut K.dm d c (mres.map (·.1))
      (rh <|> (if msol.all (·.isSome) then some (K.dm.recOf d (solved msol)) else none))) sE).isSome) →
    ∃ (res : Res) (sE' : SState),
      SM.strictS K.dm.read (ctorOut K.dm d c (mres.map (·.1))
        (rh <|> (if msol.all (·.isSome) then some (K.dm.recOf d (solved msol)) else none))) sE = some (res, sE') ∧
      meanV K ρ (fun l => φ (π l)) res.2 v = res.1 ∧ (∀ T, T? = some T → StrAgree K ρ T res.2) ∧
      res.2.label = none ∧ Pre K ρ (st'.withTempT v T?) ∧ Rel K ρ φ π (st'.withTempT v T?) sE' ∧ Kept stE st' ∧
      st'.goal = stE.goal ∧
      -- the twelfth change (lead89, per-fact): the tail pops the fields, so the clause below the EXIT's profile
      TempsMeanBelow (profM st') K ρ φ π stE st' ρ K.Δ π

/-- **F6. `CtorFieldKindT`: at a typed constructor a field's returned type is a borrow type only at a field declared a
borrow** (CHECKER alone; row Q04; RESTATED by lead88 about the returned TYPES, which no rewrite touches: as first
stated, about the values on the stack, it said nothing of a field whose borrow a later field ended inside a statement's
copy, `⊥` at a borrow type, case (b) of the twelfth change; `TLAttacks88b.C1`, `C2`). Its truth leans on the tail's
check (`expectTy` of the field's returned type against its declared type at the solved parameters, each no borrow type,
`noBorrowParam`) failing at a declared type that is no borrow type: a field term not written `&A` never evaluates to a
borrow type (no borrows inside data, D48). -/
def CtorFieldKindT : Prop :=
  ∀ (m : Nat) (want : Bool) (ty : String) (c : Nat) (h : Hint) (d : IndDecl) (pts : List Term) (evs : Array Value)
    (sol : Array (Option Value)) (tys : List (Option Value)) (k : Nat) (stE st' : MState) (b : Nat)
    (v : Value) (T? : Option Value),
    Runs (ctorTail m true want ty c h d pts evs sol tys k) stE b (v, T?) st' →
    ∀ (j : Nat) (A : Value), tys[j]? = some (some (.tRef A)) → fieldTermRef d c j = true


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
    rw [runFields.eq_def]; simp only [SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT]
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

/-- **The two typedness clauses, DERIVED** (as `TypedKeptG`'s four derived clauses are: `keepsTyped_of_keepsOldTy`). -/
theorem ctorTypedKept_of (h : OldTyKeptM) :
    (∀ (m : Nat) (typed : Bool) (ty : String) (c : Nat) (hh : Hint) (pts as : List Term) (hint : Option Value),
      KeepsTyped (ctorHead m typed ty c hh pts as hint)) ∧
    (∀ (m : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat) (earlier : List Value)
      (a : Term), KeepsTyped (ctorHintRun m typed d sol c i earlier a)) :=
  ⟨fun m typed ty c hh pts as hint => keepsTyped_of_keepsOldTy (h.2.2.2.2.1 m typed ty c hh pts as hint),
   fun m typed d sol c i earlier a => keepsTyped_of_keepsOldTy (h.2.2.2.2.2 m typed d sol c i earlier a)⟩

/-! F9 (`EvalKeepsTempsG`, "a field's run keeps the temporaries below it", MIXED, OPEN row 158) is DELETED (lead88,
the twelfth change's first test use): the count of the earlier fields from the third whole-checker fact
(`Machine.machineTemps`), each one's meaning from the field run's own clause (`TempsMean`, `StackOk.across`). What it
ASSUMED is now stated: the borrow case (a field holding a label) is excluded by the fields' declared types
(`CtxS.noRefField`, the tail's check `CtorFieldKindT`), a rewrite's meaning by the clause. -/

/-- What every term of the fields satisfies at the constructor's entry (the parts of `EvalAt`'s entry conditions the
constructor's own give each field). -/
def FieldsOk (K : RunCtx) (ρ : Assignment) (φ : Future) (st : MState) (as : List Term) : Prop :=
  ∀ a ∈ as, a.valsOk (Strict.ValsE K ρ φ) ∧ a.absBelow st.absTy.size ∧ a.EmbTyped K ρ st ∧ a.CurHeadOnly K ∧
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
    meanV K ρ (fun l => φ (π l)) x.2 w = x.1 ∧ x.2.label = (Value.heldLabel w).map π ∧ WaitOk w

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

theorem TopTempsAre.withTempT {st : MState} {ts : List Value} (h : TopTempsAre st ts) (v : Value)
    (T? : Option Value) : TopTempsAre (st.withTempT v T?) (ts ++ [v]) := by
  obtain ⟨fr, hfr, hle, hdrop⟩ := h
  have htop : (st.withTempT v T?).env[(st.withTempT v T?).env.size - 1]? =
      some { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T? } := by
    simp only [MState.withTempT, Array.size_modify, Array.getElem?_modify, if_true, hfr]; rfl
  refine ⟨_, htop, by simp; omega, ?_⟩
  simp only [Array.size_push, Array.toList_push, List.length_append, List.length_singleton]
  rw [show fr.temps.size + 1 - (ts.length + 1) = fr.temps.size - ts.length by omega,
    List.drop_append_of_le_length (by simp), hdrop]

theorem StClean.withTempT {st : MState} {v : Value} {T? : Option Value} (hs : StClean st)
    (hv : ValClean st.absTy.size v) (hvr : v.borrowBelowRoot = false) : StClean (st.withTempT v T?) := by
  refine hs.of_env fun fr hfr => ?_
  simp only [Array.toList_modify] at hfr
  rcases mem_modify_cases hfr with h₁ | ⟨fr₀, h₀, rfl⟩
  · exact .inl h₁
  · right
    have hc := hs.frame h₀
    refine ⟨fun w hw => ?_, hc.2⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hc.1 w hw
    · exact ⟨hv, hvr⟩

/-- The stack's clause moves across an extension (its values are in Ω: the invariant bounds them). -/
theorem StackOk.ext {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} {ts : List Value} {mres : List Res} (h : StackOk K ρ φ π st ts mres) (hp : Pre K ρ st)
    (he : Ext K ρ π st st' ρ' Δ' π') (ht : TopTempsAre st' ts) : StackOk { K with Δ := Δ' } ρ' φ π' st' ts mres := by
  refine ⟨ht, h.2.1, fun j w x hw hx => ?_⟩
  obtain ⟨hm, hl, ho⟩ := h.2.2 j w x hw hx
  obtain ⟨b1, b2, b3⟩ := bounds_of_values hp (mem_values_of_topTemps h.1 (List.mem_of_getElem? hw))
  refine ⟨(meanV_of_ext he hp.ctx.noLabel b1 b2 x.2).trans hm, ?_, ho⟩
  rw [hl]
  cases hh : Value.heldLabel w with
  | none => rfl
  | some l => simp only [Option.map_some, he.ren l (b3 l hh)]

theorem meanParams_of_ext {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} (he : Ext K ρ π st st' ρ' Δ' π') (hK : ∀ n, (K.C.global n).2.label = none) (d : IndDecl) :
    ∀ (ps : List Value) (i : Nat) (earlier : List Sem),
    (∀ p ∈ ps, (∀ σ, p.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧
      ∀ l, p.hasLoanM l = true → l < st.nextLoan) →
    meanParams { K with Δ := Δ' } ρ' (fun l => φ (π' l)) d i earlier ps =
      meanParams K ρ (fun l => φ (π l)) d i earlier ps
  | [], _, _, _ => by simp only [meanParams]
  | p :: ps, i, earlier, hb => by
    have hp := hb p (List.mem_cons_self ..)
    simp only [meanParams]
    rw [meanV_of_ext he hK hp.1 hp.2,
      meanParams_of_ext he hK d ps _ _ fun q hq => hb q (List.mem_cons_of_mem _ hq)]

/-- The alignment moves across an extension: its parameters by its own bound clause, the returned values by theirs. -/
theorem CtorAlign.ext {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} {d : IndDecl} {sol : Array (Option Value)} {earlier : List Value} {rh : Option Rec}
    {msol : List (Option Sem)} {mres : List Res}
    (h : CtorAlign K ρ (fun l => φ (π l)) st d sol earlier rh msol mres) (he : Ext K ρ π st st' ρ' Δ' π')
    (hK : ∀ n, (K.C.global n).2.label = none) (heb : EarlierBound st earlier) :
    CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) st' d sol earlier rh msol mres := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hps : ∀ ps : List Value, sol.toList = ps.map some → ∀ p ∈ ps,
      (∀ σ, p.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ ∀ l, p.hasLoanM l = true → l < st.nextLoan := by
    intro ps hps p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have : sol[j]? = some (some ps[j]) := by
      rw [← Array.getElem?_toList, hps]; simp [hj]
    exact h8 j _ this
  refine ⟨h1, h2, fun r hr => ?_, h4, fun hn hall => ?_, h6, fun j w x hw hx => ?_, fun j p hp => ?_⟩
  · obtain ⟨ps, e1, e2⟩ := h3 r hr
    exact ⟨ps, e1, by rw [meanParams_of_ext he hK d ps 0 [] (hps ps e1)]; exact e2⟩
  · obtain ⟨ps, e1, e2⟩ := h5 hn hall
    exact ⟨ps, e1, by rw [meanParams_of_ext he hK d ps 0 [] (hps ps e1)]; exact e2⟩
  · obtain ⟨b1, b2⟩ := heb w (List.mem_of_getElem? hw)
    rw [meanV_of_ext he hK b1 b2]; exact h7 j w x hw hx
  · obtain ⟨b1, b2⟩ := h8 j p hp
    exact ⟨fun σ hσ => Nat.lt_of_lt_of_le (b1 σ hσ) he.abs, fun l hl => Nat.lt_of_lt_of_le (b2 l hl) he.lab⟩

/-- The alignment with its earlier values replaced by others meaning the same results. -/
theorem CtorAlign.restack {K : RunCtx} {ρ : Assignment} {ψ : Future} {st : MState} {d : IndDecl}
    {sol : Array (Option Value)} {earlier ts : List Value} {rh : Option Rec} {msol : List (Option Sem)}
    {mres : List Res} (h : CtorAlign K ρ ψ st d sol earlier rh msol mres) (hl : ts.length = mres.length)
    (hm : ∀ (j : Nat) (w : Value) (x : Res), ts[j]? = some w → mres[j]? = some x → meanV K ρ ψ x.2 w = x.1) :
    CtorAlign K ρ ψ st d sol ts rh msol mres :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hl, hm, h.2.2.2.2.2.2.2⟩

/-- A value's kind at a type carries to another holding the same label, renamed. -/
theorem kindOf_of_label {w w' T : Value} {π π' : Nat → Nat} {lab : Option Nat}
    (h1 : lab = (Value.heldLabel w).map π) (h2 : lab = (Value.heldLabel w').map π') (hk : w.KindOf (some T)) :
    w'.KindOf (some T) := by
  intro T' hT l c hw'
  subst hw'
  cases w with
  | borrow l0 c0 => exact hk T' hT l0 c0 rfl
  | _ => simp [Value.heldLabel] at h1; rw [h1] at h2; simp [Value.heldLabel] at h2

/-- `runFields`' first field: its run at the hint `runFields` hands it, and the rest from there. -/
theorem runFields_cons_inv {K : RunCtx} {ρ : Assignment} {φ : Future} {d : IndDecl} {c : Nat} {rh : Option Rec}
    {i : Nat} {msol : List (Option Sem)} {earlier : List Sem} {a : Term} {as : List Term} {s : SState} {FT : Term}
    (hFT : fieldTerm d c i = some FT) (hok : (runFields K ρ φ false d c i rh msol earlier (a :: as) s).isSome) :
    ∃ (r : Res) (s₁ : SState), runT K ρ φ false (fieldHintR K d c i rh msol earlier a) a s = some (r, s₁) ∧
      (runFields K ρ φ false d c (i + 1) rh (unifyTyS K.dm d.params.length FT r.2 msol) (earlier ++ [r.1]) as
        s₁).isSome := by
  simp only [fieldHintR, hFT]
  rw [runFields.eq_def] at hok; simp only [SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT] at hok
  split at hok
  · rename_i r s₁ heq
    refine ⟨r, s₁, heq, ?_⟩
    by_cases hc : (r.2.label.isSome && !fieldTermRef d c i) = true
    · rw [if_pos hc] at hok; cases hok
    · rw [if_neg hc] at hok
      revert hok
      generalize runFields K ρ φ false d c (i + 1) rh _ _ as s₁ = o
      intro hok; cases o <;> simp_all
  · cases hok

/-- `runFields`' label test at its first field (lead88): the field's result holds no label, or the field is declared
a borrow type. -/
theorem runFields_cons_label {K : RunCtx} {ρ : Assignment} {φ : Future} {d : IndDecl} {c : Nat} {rh : Option Rec}
    {i : Nat} {msol : List (Option Sem)} {earlier : List Sem} {a : Term} {as : List Term} {s s₁ : SState} {FT : Term}
    {r : Res} (hFT : fieldTerm d c i = some FT) (hok : (runFields K ρ φ false d c i rh msol earlier (a :: as) s).isSome)
    (hx : runT K ρ φ false (fieldHintR K d c i rh msol earlier a) a s = some (r, s₁)) :
    r.2.label = none ∨ fieldTermRef d c i = true := by
  simp only [fieldHintR, hFT] at hx
  rw [runFields.eq_def] at hok; simp only [SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT] at hok
  split at hok
  · rename_i r' s' heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans heq))
    by_cases hc : (r.2.label.isSome && !fieldTermRef d c i) = true
    · rw [if_pos hc] at hok; cases hok
    · cases hl : r.2.label with
      | none => exact .inl rfl
      | some l => right; rw [hl] at hc; simpa using hc
  · cases hok

/-- The head looked its declaration up in the state's declarations. -/
theorem ctorHead_found {m : Nat} {typed : Bool} {ty : String} {c : Nat} {h : Hint} {pts as : List Term}
    {hint : Option Value} {st st' : MState} {b : Nat} {r : IndDecl × Array (Option Value) × Array Value × Bool × Bool}
    (hh : Runs (ctorHead m typed ty c h pts as hint) st b r st') : ∃ d₀, st.inds.find? (·.name == ty) = some d₀ := by
  unfold ctorHead at hh
  obtain ⟨d₀, s₁, b₁, hl, -⟩ := Runs.bind_inv hh
  exact ⟨d₀, (runs_lookupInd_inv hl).2⟩

/-- The loop's types are an extension of its entry's. -/
theorem ctorLoop_tys {m : Nat} {typed stmtC wantFields : Bool} {d : IndDecl} {c : Nat} :
    ∀ {i : Nat} {sol solF : Array (Option Value)} {ws0 wsF : List Value} {tys tysF : List (Option Value)}
      {as : List Term} {st stF : MState},
    CtorLoop m typed stmtC wantFields d c i sol ws0 tys as st solF wsF tysF stF → ∃ rest, tysF = tys ++ rest := by
  intro i sol solF ws0 wsF tys tysF as st stF hl
  induction hl with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons _ _ _ _ _ ih =>
    obtain ⟨rest, h⟩ := ih
    exact ⟨_ :: rest, by rw [h, List.append_assoc]; rfl⟩

/-- **The earlier fields across a field's run** (lead88, the twelfth change's first test use; `EvalKeepsTempsG`
DELETED): the COUNT from the third whole-checker fact (`TempsKept`: the profile kept, so the top frame holds as many
temporaries), each one's MEANING from the run's own clause (`TempsMean`: case (a), since a field held at no label
cannot be in case (b)). -/
theorem StackOk.across {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} {ts : List Value} {mres : List Res} (h : StackOk K ρ φ π st ts mres)
    (hlf : ∀ (j : Nat) (x : Res), mres[j]? = some x → x.2.label = none ∧ Strict.GoodRes K.dm.read x)
    (hkt : Machine.TempsKept st st') (hTM : TempsMean K ρ φ π st st' ρ' Δ' π') :
    ∃ ts' : List Value, TopTempsAre st' ts' ∧ ts'.length = ts.length ∧
      ∀ (j : Nat) (w : Value) (x : Res), ts'[j]? = some w → mres[j]? = some x →
        meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) x.2 w = x.1 ∧ x.2.label = (Value.heldLabel w).map π' ∧
          WaitOk w := by
  obtain ⟨fr, hfr, hle, hdrop⟩ := h.1
  have hp := hkt.1
  have hsz : st'.env.size = st.env.size := by
    have := congrArg List.length hp
    simpa [Machine.prof] using this
  have hpos : st.env.size - 1 < st.env.size := (Array.getElem?_eq_some_iff.1 hfr).1
  obtain ⟨fr', hfr'⟩ : ∃ fr', st'.env[st'.env.size - 1]? = some fr' :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  have htsz : fr'.temps.size = fr.temps.size := by
    have := congrArg (fun P : List Nat => P[st.env.size - 1]?) hp
    simp only [Machine.prof, List.getElem?_map, Array.getElem?_toList] at this
    rw [← hsz, hfr', hsz, hfr] at this
    simpa using this
  have hlen' : (fr'.temps.toList.drop (fr'.temps.size - ts.length)).length = ts.length := by simp; omega
  refine ⟨fr'.temps.toList.drop (fr'.temps.size - ts.length), ⟨fr', hfr', by omega, by rw [hlen']⟩, hlen', ?_⟩
  · intro j w' x hw' hx
    have hj : j < ts.length := by
      have := List.getElem?_eq_some_iff.1 hw' |>.1
      simp at this; omega
    obtain ⟨w, hw⟩ : ∃ w, ts[j]? = some w := ⟨_, List.getElem?_eq_getElem hj⟩
    have hk₀ : tempAtM st (st.env.size - 1) (fr.temps.size - ts.length + j) = some w := by
      rw [← hdrop, List.getElem?_drop] at hw
      simp only [tempAtM, hfr, Option.bind_some]
      simpa using hw
    have hk₁ : tempAtM st' (st.env.size - 1) (fr.temps.size - ts.length + j) = some w' := by
      rw [List.getElem?_drop, htsz] at hw'
      simp only [tempAtM, ← hsz, hfr', Option.bind_some]
      simpa using hw'
    have hlt : fr.temps.size - ts.length + j < (profM st).getD (st.env.size - 1) 0 := by
      simp only [profM, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, hfr]
      simp; omega
    obtain ⟨hmean, hlab, hwo⟩ := h.2.2 j w x hw hx
    obtain ⟨w'', hw'', hkw⟩ := hTM _ _ w hlt hk₀ hwo
    rw [hk₁] at hw''
    cases hw''
    obtain ⟨hln, hgood⟩ := hlf j x hx
    have hhl : Value.heldLabel w = none := by
      rw [hln] at hlab; exact Option.map_eq_none_iff.1 hlab.symm
    rcases hkw with ⟨hl', -, hwo', hm'⟩ | ⟨hs, -⟩
    · exact ⟨hm' x hgood hmean, by rw [hln, hl', hhl]; rfl, hwo'⟩
    · rw [hhl] at hs; cases hs

theorem getElem?_append_one {α : Type _} {l : List α} {x y : α} {j : Nat} (h : (l ++ [x])[j]? = some y) :
    (j < l.length ∧ l[j]? = some y) ∨ (j = l.length ∧ y = x) := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · left; rw [List.getElem?_append_left hj] at h; exact ⟨hj, h⟩
  · right; rw [List.getElem?_append_right hj] at h
    rcases Nat.lt_or_ge (j - l.length) 1 with h1 | h1
    · have e : j - l.length = 0 := by omega
      rw [e] at h; simp at h; exact ⟨by omega, h.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- **L1. Along `CtorLoop`** (lead82: no `sorry`; it assumes F3, F4, F7, F8 (`OldTyKeptM`), F9, `EvalTypedTyG`, `TypedKeptG` and
`MachineClean` as hypotheses): the induction hypothesis at each field's run, at the checker's hint, which `CtorHintG`
makes the reference's (outside the excluded case, D419: an embedded `⋆` or sealed program handed no hint); the
alignment extended by `CtorSolG`; the reference's field runs (`RefFields`) at the constructor's own context `K, ρ₀`
(by `runT_congrA`: the fields name only the entry's unknowns). It carries TWO lists (RULING-82-F9): the values the field
runs RETURNED (`ws0`, what each hint is computed from: in the alignment, moved across each extension by `CtorAlign.ext`
under `EarlierBound`), and the earlier fields AS THE STACK HOLDS THEM (`ts0`, which a later field's run may rewrite by
a recorded substitution: `StackOk`, carried by `EvalKeepsTempsG`); the value is built from the second. -/
theorem ctorLoop_sim (hH : CtorHintG) (hSo : CtorSolG) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG)
    (hTK : TypedKeptG) (hOT : OldTyKeptM) (hT : Machine.MachineTempsAll) (hcl : MachineClean)
    {K : RunCtx}
    (hc : Strict.FundCtx K) {φ : Future} {m : Nat}
    (ih : IH K φ (m + 1)) {ρ₀ : Assignment} {π₀ : Nat → Nat} {st₀ : MState} {typed wantFields : Bool}
    {d : IndDecl} {c : Nat} (hnr : ∀ j, fieldTermRef d c j = false) :
    ∀ {i : Nat} {sol solF : Array (Option Value)} {ws0 wsF : List Value} {tys tysF : List (Option Value)}
      {as : List Term} {st stF : MState},
    CtorLoop m typed false wantFields d c i sol ws0 tys as st solF wsF tysF stF →
    ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (s : SState) (rh : Option Rec) (msol : List (Option Sem))
      (mres : List Res) (ts0 : List Value),
    ws0.length = i → tys.length = i → UcEntry K typed st → DecTab K.D stF →
    Ext K ρ₀ π₀ st₀ st ρ Δ π → SeamAt { K with Δ := Δ } ρ φ π st s → st.tailNext = false → st.tailDecl = none →
    CtorAlign { K with Δ := Δ } ρ (fun l => φ (π l)) st d sol ws0 rh msol mres → EarlierBound st ws0 →
    StackOk { K with Δ := Δ } ρ φ π st ts0 mres →
    (∀ (j : Nat) (w T : Value), ts0[j]? = some w → tys[j]? = some (some T) → w.KindOf (some T)) →
    (typed = true → ∀ (j : Nat) (T : Option Value), tys[j]? = some T → T.isSome) →
    FieldsOk K ρ₀ φ st₀ as → (∀ a ∈ as, a.EmbTyped { K with Δ := Δ } ρ st) →
    (typed = false → (runFields K ρ₀ φ false d c i rh msol (mres.map (·.1)) as s).isSome) →
    (typed = true → ∀ (j : Nat) (A : Value), tysF[j]? = some (some (.tRef A)) → False) →
    (∀ (j : Nat) (x : Res), mres[j]? = some x → x.2.label = none ∧ Strict.GoodRes K.dm.read x) →
    ∃ (ΔF : Nat → TyS) (ρF : Assignment) (πF : Nat → Nat) (rs : List Res) (msolF : List (Option Sem)) (sF : SState)
      (tsF : List Value),
      RefFields K ρ₀ φ d c rh i msol (mres.map (·.1)) as s rs msolF sF ∧
      Ext K ρ₀ π₀ st₀ stF ρF ΔF πF ∧ SeamAt { K with Δ := ΔF } ρF φ πF stF sF ∧ stF.tailNext = false ∧
      stF.tailDecl = none ∧ CtorAlign { K with Δ := ΔF } ρF (fun l => φ (πF l)) stF d solF wsF rh msolF (mres ++ rs) ∧
      StackOk { K with Δ := ΔF } ρF φ πF stF tsF (mres ++ rs) ∧ Kept st stF ∧
      hintM { K with Δ := ΔF } ρF stF.goal = hintM { K with Δ := Δ } ρ st.goal ∧
      (∀ (j : Nat) (w T : Value), tsF[j]? = some w → tysF[j]? = some (some T) → w.KindOf (some T)) ∧
      (typed = true → ∀ (j : Nat) (T : Option Value), tysF[j]? = some T → T.isSome) ∧
      tysF.length = wsF.length ∧ wsF.length = i + as.length ∧ rs.length = as.length ∧
      (∀ (j : Nat) (x : Res), (mres ++ rs)[j]? = some x → x.2.label = none ∧ Strict.GoodRes K.dm.read x) ∧
      TempsMean { K with Δ := Δ } ρ φ π st stF ρF ΔF πF := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro i sol solF ws0 wsF tys tysF as st stF hl
  induction hl with
  | nil =>
    intro Δ ρ π s rh msol mres ts0 hw ht hue hD he hseam htn htd hal heb hstk hkind htyT hfo het hok hnoB hlf
    refine ⟨Δ, ρ, π, [], msol, s, ts0, .nil, he, hseam, htn, htd, by simpa using hal, by simpa using hstk,
      Kept.rfl' _, rfl, hkind, htyT, by rw [hw, ht], by simp [hw], rfl, fun j x hj => hlf j x (by simpa using hj),
      TempsMean.refl _ _ _ _ _⟩
  | @cons i sol sol' solF ws0 wsF tys tysF a as st sH s₁ s₂ stF fh w T FT bH b₁ b₂ hFT hHr hE hS hrest ihL =>
    intro Δ ρ π s rh msol mres ts0 hw ht hue hD he hseam htn htd hal heb hstk hkind htyT hfo het hok hnoB hlf
    -- the field's entry conditions at the constructor's entry context, narrowed from `FieldsOk`
    obtain ⟨hvA, habA, -, hchoA, hembA, hnhA⟩ := hfo a (List.mem_cons_self ..)
    have hfoR : FieldsOk K ρ₀ φ st₀ as := fun a' ha' => hfo a' (List.mem_cons_of_mem _ ha')
    have hK : ∀ n, (K.C.global n).2.label = none := fun n => (hc.globals n).2
    -- (1) the hint, `CtorHintG`: under an extension, the entry conditions, the alignment, a clean hint
    obtain ⟨ρH, ΔH, πH, heH, hseamH, hkeptH, hgoalH, htnH, htdH, httH, halH, hhbH, hgcH, heqH, hTH⟩ :=
      hH { K with Δ := Δ } ρ φ π m typed d sol c i ws0 a st sH s bH fh rh msol mres hseam hal
        (valsCongrA K Δ ρ₀ ρ φ a (fun σ hσ => let ⟨e1, e2⟩ := he.agree σ (habA σ hσ); ⟨e1.symm, e2.symm⟩) hvA)
        (absBelow_mono habA he.abs) hHr
    -- (2) the induction hypothesis at the field's run, from the hint's exit with the flag `demand` writes
    have hE' := runs_stmtArgIf_false hE
    have hk₀ : Kern sH { sH with wantTy := wantFields } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have heAll : Ext K ρ₀ π₀ st₀ sH ρH ΔH πH := he.trans heH
    have hagA : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔH ρ₀ ρH σ := fun σ hσ => by
      obtain ⟨e1, e2⟩ := heAll.agree σ (habA σ hσ)
      exact ⟨e1.symm, e2.symm⟩
    have hvH := valsCongrA K ΔH ρ₀ ρH φ a hagA hvA
    have g₅ : TablesGrow s₂ (s₂.withTempT w T) :=
      ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
    have hDs₁ : DecTab K.D s₁ :=
      hD.back ((hS.grows (grows_ctorSolStep _ _ _ _ _)).trans (g₅.trans (ctorLoop_grows hrest)))
    -- the reference's first field: at the constructor's own context it is its run at the checker's hint, or (lead85,
    -- the general statement's eleventh change, D427: an unchecked field handed no hint at an open form) at its own hint
    obtain ⟨Hf, hHf⟩ : ∃ Hf : TyS, Hf = if typed = false ∧ fh.isNone = true ∧ a.hintOpen K.Γ = true then
        fieldHintR K d c i rh msol (mres.map (·.1)) a else hintM { K with Δ := ΔH } ρH fh := ⟨_, rfl⟩
    have heqA : ∀ (tl : Bool) (s₀ : SState), runT K ρ₀ φ tl (fieldHintR K d c i rh msol (mres.map (·.1)) a) a s₀ =
        runT { K with Δ := ΔH } ρH φ tl Hf a s₀ := fun tl s₀ => by
      by_cases hO : typed = false ∧ fh.isNone = true ∧ a.hintOpen K.Γ = true
      · rw [hHf, if_pos hO]; exact runT_congrA K ΔH ρ₀ ρH φ tl a _ s₀ hagA
      · rw [hHf, if_neg hO]
        exact (runT_congrA K Δ ρ₀ ρ φ tl a _ s₀ fun σ hσ =>
          let ⟨e1, e2⟩ := he.agree σ (habA σ hσ); ⟨e1.symm, e2.symm⟩).trans
          (heqH (fun ⟨h1, h2, h3⟩ => hO ⟨h1, by rw [h2]; rfl, h3⟩) tl s₀)
    have hokA : typed = false → (runT { K with Δ := ΔH } ρH φ { sH with wantTy := wantFields }.tailNext
        Hf a s).isSome := by
      intro hty
      obtain ⟨r0, s0, hx0, -⟩ := runFields_cons_inv hFT (hok hty)
      show (runT _ _ _ sH.tailNext _ a s).isSome
      rw [htnH, htn, ← heqA, hx0]; rfl
    have hembA' : a.EmbTyped { K with Δ := ΔH } ρH { sH with wantTy := wantFields } :=
      ((ctorTypedKept_of hOT).2 m typed d sol c i ws0 a { K with Δ := Δ } ρ π st sH bH fh ρH ΔH πH a none none
        hseam.1 hHr heH hseamH.1 (het a (List.mem_cons_self ..))).of_absTy
        (show ({ sH with wantTy := wantFields } : MState).absTy = sH.absTy from rfl)
    have hOutA : OutL { K with Δ := ΔH } ρH φ πH { sH with wantTy := wantFields } s₁ s
        (runT { K with Δ := ΔH } ρH φ { sH with wantTy := wantFields }.tailNext Hf a) w T a ∧
        Kept { sH with wantTy := wantFields } s₁ ∧ w.KindOf T := by
      by_cases hO : typed = false ∧ fh.isNone = true ∧ a.hintOpen K.Γ = true
      · -- the open case (D427): the induction hypothesis at the reference's own hint
        obtain ⟨rfl, hn, ho⟩ := hO
        obtain rfl : fh = none := Option.isNone_iff_eq_none.mp hn
        exact (ih m (by omega) ΔH ρH).2.2 K.uc a ho { sH with wantTy := wantFields } s₁ Hf w T s πH
          (hue.mono (Nat.le_of_eq hkeptH.size.symm)) (hseamH.2.2.2.2.2.1.of_modeEq ⟨rfl, rfl, rfl, rfl⟩ rfl)
          hseamH.2.2.2.2.2.2 (.inl (htdH.trans htd)) (hseamH.1.of_kern hk₀) (hseamH.2.1.of_kern hk₀)
          (hseamH.2.2.1.of_kern hk₀) hseamH.2.2.2.1 hvH
          (absBelow_mono habA heAll.abs) hembA' (hchoA.of_cur rfl) ⟨hseamH.2.2.2.2.1.of_kern hk₀, hembA, .of_optTyClean hgcH⟩ hnhA (hokA rfl) hDs₁ none
          (optTyClean_none _) b₁ hE'
      · have hH : Hf = hintM { K with Δ := ΔH } ρH fh := by rw [hHf, if_neg hO]
        rw [hH] at hokA ⊢
        exact (ih m (by omega) ΔH ρH).1 K.uc a { sH with wantTy := wantFields } s₁ typed fh
          w T s πH (hue.mono (Nat.le_of_eq hkeptH.size.symm)) (hseamH.2.2.2.2.2.1.of_modeEq ⟨rfl, rfl, rfl, rfl⟩ rfl)
          (fun _ => htnH.trans htn)
          hseamH.2.2.2.2.2.2 (.inl (htdH.trans htd)) (hseamH.1.of_kern hk₀) (hseamH.2.1.of_kern hk₀)
          (hseamH.2.2.1.of_kern hk₀) hseamH.2.2.2.1 hvH
          (absBelow_mono habA heAll.abs) hembA' (hchoA.of_cur rfl) hhbH ⟨hseamH.2.2.2.2.1.of_kern hk₀, hembA, .of_optTyClean hgcH⟩ hnhA hokA hDs₁ none
          (optTyClean_none _) b₁ hE'
    obtain ⟨hOut, hKeptA, hKindA⟩ := hOutA
    obtain ⟨ρ'', Δ'', π'', r, s', heO, hx, hmean, hagr, hlab, hpre, hrel, -, hgoalO, hTO⟩ := hOut
    -- (3) what the field's run leaves: the flags clear, the reference's run, its good state, the state clean
    obtain ⟨htn₁, htd₁⟩ := hEF m typed a fh none _ s₁ b₁ (w, T) hE'
    have htnH' : ({ sH with wantTy := wantFields } : MState).tailNext = false := htnH.trans htn
    rw [htnH'] at hx
    have hx' : runT K ρ₀ φ false (fieldHintR K d c i rh msol (mres.map (·.1)) a) a s = some (r, s') := by
      rw [heqA]; exact hx
    obtain ⟨hgr, -, -, hS'⟩ := Strict.fund_all (K := { K with Δ := ΔH }) ⟨hc.globals, hc.sorts⟩ a (valsP_of_E hvH) false _ s s' r
      hseamH.2.2.2.1 hx
    obtain ⟨hcl₁, hcv, -, -, hcvr⟩ := eval_clean hcl (hseamH.2.2.2.2.1.of_kern hk₀)
      ⟨absBelow_mono habA heAll.abs, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hembA, embOk_bbr hembA⟩ hgcH hE'
    -- the field's value is vouched for (`EvalRetLFG`, lead89): the next fields' runs keep it (the clause's premise)
    have hwoW : WaitOk w := eval_waitOk hRet (hseamH.2.2.2.2.1.of_kern hk₀)
      ⟨absBelow_mono habA heAll.abs, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hembA, embOk_bbr hembA⟩ hgcH hE'
    have heO' : Ext { K with Δ := ΔH } ρH πH sH s₁ ρ'' Δ'' π'' := ⟨heO.abs, heO.lab, heO.agree, heO.ren⟩
    have hmr : mres.length = i := hal.2.2.2.2.2.1.symm.trans hw
    -- the field's value holds no label (lead88): typed, its returned type is no borrow type (the tail's check,
    -- `hnoB`); unchecked, the reference's label test at a field not declared a borrow (`hnr`, `CtxS.noRefField`)
    have hlr : r.2.label = none := by
      cases typed with
      | false =>
        rcases runFields_cons_label hFT (hok rfl) hx' with h0 | h0
        · exact h0
        · rw [hnr i] at h0; cases h0
      | true =>
        rw [hlab]
        cases hh : Value.heldLabel w with
        | none => rfl
        | some l =>
          exfalso
          obtain ⟨c', hwc⟩ : ∃ c', w = .borrow l c' := by
            cases w with
            | borrow l0 c0 => simp only [Value.heldLabel, Option.some.injEq] at hh; exact ⟨c0, by rw [hh]⟩
            | _ => simp [Value.heldLabel] at hh
          obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.1
            (hTT { K with Δ := ΔH } ρH m a fh _ s₁ b₁ w T (hseamH.1.of_kern hk₀) hE')
          obtain ⟨A, hA⟩ := hKindA T' hT' l c' hwc
          obtain ⟨rest, hrest'⟩ := ctorLoop_tys hrest
          exact hnoB rfl tys.length A (by rw [hrest', hT', hA]; simp)
    -- (4) the earlier fields on the stack, across the hint's run and the field's: the count from the third
    -- whole-checker fact (`machineTemps`), each one's meaning from the field run's own clause (`hTO`, the twelfth
    -- change, case (a)); `EvalKeepsTempsG` (F9) DELETED (lead88)
    have hstkH := hstk.ext hseam.1 heH (httH _ hstk.1)
    have hRL : Machine.RefsLF { sH with wantTy := wantFields } :=
      fun p hp => ((hseamH.2.2.2.2.1.of_kern hk₀).2.2.2.1 p.1 p.2 hp).2.2.2
    obtain ⟨hkt, -⟩ := Machine.keepsTemps_eval hT m typed a fh none _ b₁ (w, T) s₁ hRL hE'
    obtain ⟨ts1, htt1, hlen1, hm1⟩ := StackOk.across (st := { sH with wantTy := wantFields }) hstkH hlf hkt hTO
    -- (5) the parameters solved after the field (`CtorSolG`), the alignment moved across the field's extension first
    have halO := CtorAlign.ext halH heO' (fun n => hK n) (heb.mono heH.abs heH.lab)
    obtain ⟨hs₂, halS⟩ := hSo { K with Δ := Δ'' } ρ'' (fun l => φ (π'' l)) m d c i FT sol sol' ws0 w T rh msol mres r
      s₁ s₁ s₂ b₂ hFT hw halO (Nat.le_refl _) (Nat.le_refl _) hmean (fun T₀ e ho => hagr T₀ e ho) hS
    subst s₂
    -- (6) the state with the field pushed: the next field's entry conditions there
    have hszN : (s₁.withTempT w T).env.size = st.env.size := by
      rw [show (s₁.withTempT w T).env.size = s₁.env.size by simp [MState.withTempT], hKeptA.size]
      exact hkeptH.size
    have hrtN : RecTie { K with Δ := Δ'' } ρ'' (s₁.withTempT w T) :=
      (hseamH.2.1.of_kern hk₀).move hKeptA.stack heO.abs fun σ hσ => (heO.agree σ hσ).1
    have hseamN : SeamAt { K with Δ := Δ'' } ρ'' φ π'' (s₁.withTempT w T) s' :=
      ⟨hpre, hrtN, hrel, hS', hcl₁.withTempT hcv hcvr,
        ((hseamH.2.2.2.2.2.1.of_modeEq (⟨rfl, rfl, rfl, rfl⟩ : ModeEq sH { sH with wantTy := wantFields }) rfl).of_kept
          hKeptA).of_modeEq (⟨rfl, rfl, rfl, rfl⟩ : ModeEq s₁ (s₁.withTempT w T)) rfl,
        by rw [hszN]; exact hseam.2.2.2.2.2.2⟩
    have heN₁ : Ext K ρ₀ π₀ st₀ s₁ ρ'' Δ'' π'' := heAll.trans heO'
    have heN : Ext K ρ₀ π₀ st₀ (s₁.withTempT w T) ρ'' Δ'' π'' := ⟨heN₁.abs, heN₁.lab, heN₁.agree, heN₁.ren⟩
    have heS : Ext { K with Δ := Δ } ρ π st s₁ ρ'' Δ'' π'' := heH.trans heO'
    have hebN : EarlierBound (s₁.withTempT w T) (ws0 ++ [w]) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (heb.mono heS.abs heS.lab) v hv
      · rw [List.mem_singleton.mp hv]
        obtain ⟨b1, b2, -⟩ := bounds_of_values (w := w) hpre
          (mem_values_of_topTemps (htt1.withTempT w T) (List.mem_append_right _ (List.mem_singleton_self w)))
        exact ⟨b1, b2⟩
    have hstkN : StackOk { K with Δ := Δ'' } ρ'' φ π'' (s₁.withTempT w T) (ts1 ++ [w]) (mres ++ [r]) := by
      refine ⟨htt1.withTempT w T, by simp [hlen1, hstk.2.1], fun j v x hv hx => ?_⟩
      rcases getElem?_append_one hv with ⟨hj, hv'⟩ | ⟨hj, rfl⟩
      · rw [List.getElem?_append_left (by rw [← hstk.2.1, ← hlen1]; exact hj)] at hx
        exact hm1 j v x hv' hx
      · have e : j = mres.length := by rw [hj, hlen1, hstk.2.1]
        rw [e] at hx; simp at hx; subst hx; exact ⟨hmean, hlab, hwoW⟩
    have hkindN : ∀ (j : Nat) (v T₁ : Value), (ts1 ++ [w])[j]? = some v → (tys ++ [T])[j]? = some (some T₁) →
        v.KindOf (some T₁) := by
      intro j v T₁ hv hT₁
      rcases getElem?_append_one hv with ⟨hj, hv'⟩ | ⟨hj, rfl⟩
      · have hj0 : j < ts0.length := hlen1 ▸ hj
        have hjm : j < mres.length := hstk.2.1 ▸ hj0
        obtain ⟨v0, hv0⟩ : ∃ v0, ts0[j]? = some v0 := ⟨_, List.getElem?_eq_getElem hj0⟩
        obtain ⟨x, hx⟩ : ∃ x, mres[j]? = some x := ⟨_, List.getElem?_eq_getElem hjm⟩
        rw [List.getElem?_append_left (by rw [ht, ← hmr]; exact hjm)] at hT₁
        exact kindOf_of_label (hstk.2.2 j v0 x hv0 hx).2.1 (hm1 j v x hv' hx).2.1 (hkind j v0 T₁ hv0 hT₁)
      · have e : j = tys.length := by rw [hj, hlen1, hstk.2.1, hmr, ht]
        rw [e] at hT₁; simp at hT₁; subst hT₁; exact hKindA
    have htyTN : typed = true → ∀ (j : Nat) (T₁ : Option Value), (tys ++ [T])[j]? = some T₁ → T₁.isSome := by
      intro hty j T₁ hT₁
      rcases getElem?_append_one hT₁ with ⟨-, h'⟩ | ⟨-, hTe⟩
      · exact htyT hty j T₁ h'
      · rw [hTe]; subst hty; exact hTT { K with Δ := ΔH } ρH m a fh _ s₁ b₁ w T (hseamH.1.of_kern hk₀) hE'
    have hetN : ∀ a' ∈ as, a'.EmbTyped { K with Δ := Δ'' } ρ'' (s₁.withTempT w T) := fun a' ha' =>
      ((hTK.1 m typed a fh none { K with Δ := ΔH } ρH πH _ s₁ b₁ (w, T) ρ'' Δ'' π'' a' none (some (w, T))
        (hseamH.1.of_kern hk₀) hE' heO hpre
        (((ctorTypedKept_of hOT).2 m typed d sol c i ws0 a { K with Δ := Δ } ρ π st sH bH fh ρH ΔH πH a' none none
          hseam.1 hHr heH hseamH.1 (het a' (List.mem_cons_of_mem _ ha'))).of_absTy
          (show ({ sH with wantTy := wantFields } : MState).absTy = sH.absTy from rfl))).of_absTy
        (show (s₁.withTempT w T).absTy = s₁.absTy from rfl))
    have hlfN : ∀ (j : Nat) (x : Res), (mres ++ [r])[j]? = some x → x.2.label = none ∧ Strict.GoodRes K.dm.read x := by
      intro j x hx
      rcases getElem?_append_one hx with ⟨-, h'⟩ | ⟨-, rfl⟩
      · exact hlf j x h'
      · exact ⟨hlr, hgr⟩
    have hokR : typed = false → (runFields K ρ₀ φ false d c (i + 1) rh (unifyTyS K.dm d.params.length FT r.2 msol)
        ((mres ++ [r]).map (·.1)) as s').isSome := by
      intro hty
      obtain ⟨r0, s0, hx0, hrest0⟩ := runFields_cons_inv hFT (hok hty)
      rw [hx'] at hx0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx0)
      simpa [List.map_append] using hrest0
    -- (7) the rest of the fields, and the whole
    obtain ⟨ΔF, ρF, πF, rs, msolF, sF, tsF, hrefR, heF, hseamF, htnF, htdF, halF, hstkF, hkeptF, hgoalF, hkindF,
        htyF, hlenT, hlenW, hlenR, hlfF, hTF⟩ :=
      ihL Δ'' ρ'' π'' s' rh (unifyTyS K.dm d.params.length FT r.2 msol) (mres ++ [r]) (ts1 ++ [w]) (by simp [hw])
        (by simp [ht]) (hue.mono (Nat.le_of_eq hszN.symm)) hD heN hseamN htn₁ htd₁ halS hebN hstkN hkindN htyTN
        hfoR hetN hokR hnoB hlfN
    have hkeptN : Kept st (s₁.withTempT w T) :=
      hkeptH.trans ((Kept.of_kern hk₀ ⟨rfl, rfl, rfl, rfl⟩).trans (hKeptA.trans
        ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [MState.withTempT], topReadings_withTempT _ _ _, rfl, rfl⟩))
    refine ⟨ΔF, ρF, πF, r :: rs, msolF, sF, tsF, .cons hFT hx' (by simpa [List.map_append] using hrefR), heF,
      hseamF, htnF, htdF, ?_, ?_, hkeptN.trans hkeptF, hgoalF.trans (hgoalO.trans hgoalH), hkindF, htyF, hlenT,
      by rw [hlenW, List.length_cons]; omega, by simp [hlenR], ?_, ?_⟩
    · rw [show mres ++ r :: rs = mres ++ [r] ++ rs by simp]; exact halF
    · rw [show mres ++ r :: rs = mres ++ [r] ++ rs by simp]; exact hstkF
    · rw [show mres ++ r :: rs = mres ++ [r] ++ rs by simp]; exact hlfF
    · -- the twelfth change: the hint's clause (per-fact), the field's run (the induction hypothesis's clause), the
      -- field pushed (no temporary moved), the rest of the loop
      exact hTH.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans'
        (hTO.trans' (TempsMean.withTempT.trans' hTF)))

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
  rw [runT] at hx
  simp only [hfl, SM.erasedIf, Bool.false_eq_true, if_false, SM.stmtIf, hfind, Bind.bind] at hx
  rw [show (d.sort == 0) = false by simp [hsort]] at hx
  split at hx
  · rename_i psM s₁ hp
    split at hx
    · rename_i x s₂ hf
      obtain ⟨fs, msolF⟩ := x
      simp only at hx
      split at hx
      · rename_i hcond
        exact ⟨psM, s₁, fs, msolF, s₂, hp, hf, hcond, hx⟩
      · cases hx
    · cases hx
  · cases hx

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
  rw [runT]
  simp only [hfl, SM.erasedIf, Bool.false_eq_true, if_false, SM.stmtIf, hfind, Bind.bind]
  rw [show (d.sort == 0) = false by simp [hsort]]
  unfold ctorRecBefore at hf hst
  rw [hp]
  simp only
  erw [hf]
  simp only [if_pos hok]
  exact hst

theorem hasHolePrim_of_mem : ∀ {as : List Term} {a : Term}, a ∈ as → Term.hasHolePrimList as = false →
    a.hasHolePrim = false
  | x :: xs, a, ha, h => by
    simp only [Term.hasHolePrimList, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact hasHolePrim_of_mem ha' h.2

/-- G3 (what the constructor's entry conditions give its fields). -/
theorem fieldsOk_of_ctor {K : RunCtx} {ρ : Assignment} {φ : Future} {st : MState} {ty : String} {c : Nat} {h : Hint}
    {pts as : List Term} {hint : Option Value}
    (hv : (Term.ctor ty c h pts as).valsOk (Strict.ValsE K ρ φ)) (hab : (Term.ctor ty c h pts as).absBelow st.absTy.size)
    (het : (Term.ctor ty c h pts as).EmbTyped K ρ st)
    (hcho : (Term.ctor ty c h pts as).CurHeadOnly K) (hec : EvalClean K.Γ st (.ctor ty c h pts as) hint)
    (hnh : (Term.ctor ty c h pts as).hasHolePrim = false) : FieldsOk K ρ φ st as := by
  intro a ha
  have hsub : ∀ σ, a.anyAtom (· == .abs σ) = true → (Term.ctor ty c h pts as).anyAtom (· == .abs σ) = true :=
    fun σ hσ => by simp only [Term.anyAtom, Bool.or_eq_true]; exact .inr (anyAtomList_of_mem ha hσ)
  have hv' : Term.valsOkList (Strict.ValsE K ρ φ) as := by simp only [Term.valsOk] at hv; exact hv.2
  have he' : Term.valsOkList (EmbOk K.Γ) as := by have := hec.vals; simp only [Term.valsOk] at this; exact this.2
  have hn' : Term.hasHolePrimList as = false := by
    simp only [Term.hasHolePrim, Bool.or_eq_false_iff] at hnh; exact hnh.2
  exact ⟨Term.valsOkList_mem hv' a ha, fun σ hσ => hab σ (hsub σ hσ), het.sub hsub,
    hcho.of_imp (fun _ h => Ochr.Term.headOnlyNL_of_mem ha (by simp only [Ochr.Term.headOnlyN, Bool.and_eq_true] at h; exact h.2)),
    Term.valsOkList_mem he' a ha,
    hasHolePrim_of_mem ha hn'⟩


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
    rw [runFields.eq_def] at hok; simp only [SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, Bind.bind, hFT] at hok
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

theorem grows_ctorTail (m : Nat) (typed want : Bool) (ty : String) (c : Nat) (h : Hint) (d : IndDecl)
    (pts : List Term) (evs : Array Value) (sol : Array (Option Value)) (tys : List (Option Value)) (k : Nat) :
    GrowsM (ctorTail m typed want ty c h d pts evs sol tys k) :=
  Machine.growsM_of_growsIn fun tb => by
    have ih := Machine.machineGrows (tb := tb) m
    unfold ctorTail
    grows_go ih

/-- G4 (the tail only grows the tables, so the table aligned at its end is aligned at its start). -/
theorem decTab_ctorTail {D : Decisions} {m : Nat} {typed want : Bool} {ty : String} {c : Nat} {h : Hint}
    {d : IndDecl} {pts : List Term} {evs : Array Value} {sol : Array (Option Value)} {tys : List (Option Value)}
    {k : Nat} {stE st' : MState} {b : Nat} {r : Value × Option Value}
    (hD : DecTab D st') (ht : Runs (ctorTail m typed want ty c h d pts evs sol tys k) stE b r st') : DecTab D stE :=
  hD.back (ht.grows (grows_ctorTail _ _ _ _ _ _ _ _ _ _ _ _))

/-- G6 (the tail only grows the tables) and G7 (its value is the constructor of the fields). -/
theorem ctorTail_grows {m : Nat} {typed want : Bool} {ty : String} {c : Nat} {h : Hint} {d : IndDecl}
    {pts : List Term} {evs : Array Value} {sol : Array (Option Value)} {tys : List (Option Value)} {k : Nat}
    {stE st' : MState} {b : Nat} {v : Value} {T? : Option Value}
    (ht : Runs (ctorTail m typed want ty c h d pts evs sol tys k) stE b (v, T?) st') :
    TablesGrow stE st' ∧ ∃ ps ws, v = .ind ty c h ps ws := by
  refine ⟨ht.grows (grows_ctorTail _ _ _ _ _ _ _ _ _ _ _ _), ?_⟩
  unfold ctorTail at ht
  obtain ⟨ws0, s1, b1, -, ht⟩ := Runs.bind_inv ht
  cases typed with
  | false =>
    simp only [Bool.not_false] at ht
    rw [if_pos trivial] at ht
    obtain ⟨_, s2, b2, -, ht⟩ := Runs.bind_inv ht
    -- D164's test (merged by mc5): every exit that returns returns the same value
    split at ht
    · split at ht
      · obtain ⟨_, s3, b3, -, ht⟩ := Runs.bind_inv ht
        exact ⟨_, _, (Prod.mk.inj (runs_pure_inv ht).1).1⟩
      · exact ⟨_, _, (Prod.mk.inj (runs_pure_inv ht).1).1⟩
    · exact ⟨_, _, (Prod.mk.inj (runs_pure_inv ht).1).1⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at ht
    obtain ⟨_, s2, b2, -, ht⟩ := Runs.bind_inv ht
    obtain ⟨_, s3, b3, -, ht⟩ := Runs.bind_inv ht
    obtain ⟨_, s4, b4, -, ht⟩ := Runs.bind_inv ht
    obtain ⟨_, s5, b5, -, ht⟩ := Runs.bind_inv ht
    exact ⟨_, _, (Prod.mk.inj (runs_pure_inv ht).1).1⟩

set_option maxHeartbeats 1000000 in
/-- **The constructor's core** (`CoreSimK` at `.ctor`, unerased: the table's flags `(false, false)`), from F1 to F7 and
the induction hypothesis, outside the excluded case of D419. -/
theorem ctor_coreG (hR : CtorRunG) (hHd : CtorHeadG) (hH : CtorHintG) (hSo : CtorSolG) (hT : CtorTailG)
    (hFK : CtorFieldKindT) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG) (hTK : TypedKeptG) (hOT : OldTyKeptM)
    (hMT : Machine.MachineTempsAll) (hcl : MachineClean) {K : RunCtx} (hc : Strict.FundCtx K)
    {φ : Future} {ρ : Assignment} {m : Nat} {ty : String} {c : Nat} {h : Hint} {pts as : List Term} (ih : IH K φ (m + 1)) :
    CoreSimK K ρ φ (m + 1) (.ctor ty c h pts as)
      (fun st => 0 < st.env.size) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP hTY hm hctl htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given
    hgc bh hrun
  obtain ⟨b, hctor⟩ := runs_evalCore_ctor hrun
  cases m with
  | zero =>
    exfalso; obtain ⟨L, left, log, hc⟩ := hctor
    unfold Ochr.evalCtor at hc; simp only [runMachineL_exhausted] at hc; cases hc
  | succ m =>
  obtain ⟨d, sol₀, solF, evs, stmtC, want, stF, stE, ws, tys, b₀, b₁, hhead, hloop, htail⟩ :=
    hR m typed ty c h pts as hint st st' b v T? hctor
  obtain ⟨hfind, hsort, rfl, ρ₁, Δ₁, π₁, psM, s₁, he₁, hseam₁, hkept₁, hgoal₁, htn₁, htd₁, htt₁, hpar, hpok, halign₁,
    hTHd⟩ :=
    hHd K ρ φ π m typed ty c h pts as hint st stF s b₀ d sol₀ evs stmtC want
      ⟨hp, hrt, hr, hS, hec.clean, hm, hP⟩ hec hhb hv hab hfl hok hhead
  -- the reference's fields, from its own success where untyped
  have hokF : typed = false → (runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM (hintM K ρ hint))
      (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁).isSome := by
    intro ht
    obtain ⟨⟨res, s'⟩, hx⟩ := Option.isSome_iff_exists.mp (hok ht)
    obtain ⟨psM', s₁', fs, msolF, s₂, hp', hf', -, -⟩ := runT_ctor_inv hfl hfind hsort hx
    rw [hpar] at hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
    rw [hf']; rfl
  -- no field of `d` is declared a borrow type (`CtxS.noRefField`: `d` is the declaration the head looked up in the
  -- state), so at a typed constructor no field's returned type is a borrow type (the tail's check, `CtorFieldKindT`)
  have hnr : ∀ j, fieldTermRef d c j = false := by
    obtain ⟨d₀, hf₀⟩ := ctorHead_found hhead
    have hd₀ : d = d₀ := by
      obtain ⟨t, ht⟩ := hp.ctx.inds
      have h2 : K.Γ.find? (·.name == ty) = some d₀ := by
        rw [← ht, List.find?_append, show st.norm.inds = st.inds from rfl, hf₀]; rfl
      rw [hfind] at h2; exact Option.some.inj h2
    subst hd₀
    exact hp.ctx.noRefField d (List.mem_of_find?_eq_some hf₀) c
  have hnoB : typed = true → ∀ (j : Nat) (A : Value), tys[j]? = some (some (.tRef A)) → False := by
    intro hty j A hj
    subst hty
    have := hFK m want ty c h d pts evs solF tys as.length stE st' b₁ v T? htail j A hj
    rw [hnr j] at this; cases this
  obtain ⟨ΔF, ρF, πF, rs, msolF, sF, ts, href, heF, hseamF, htnF, htdF, halignF, hstkF, hkeptL, hgoalL, hkindF, htyF,
      hlenT, hlenW, hlenR, hlfF, hTL⟩ :=
    ctorLoop_sim hH hSo hEF hTT hTK hOT hMT hcl hc (fun k hk => ih k (by omega)) hnr hloop Δ₁ ρ₁ π₁ s₁ _ _ [] []
      rfl rfl (hue.mono (Nat.le_of_eq hkept₁.size.symm)) (decTab_ctorTail hD htail) he₁ hseam₁ (htn₁.trans htn)
      (htd₁.trans htd) halign₁ (fun w hw => by simp at hw) ⟨htt₁, rfl, fun j w x hj => by simp at hj⟩
      (fun j w T hj => by simp at hj) (fun _ j T hj => by simp at hj) (fieldsOk_of_ctor hv hab het hcho hec hnh)
      (fun a ha => (ctorTypedKept_of hOT).1 m typed ty c h pts as hint K ρ π st stF b₀ _ ρ₁ Δ₁ π₁ a none none hp hhead
        he₁ hseam₁.1 (het.sub fun σ hσ => by
          simp only [Term.anyAtom, Bool.or_eq_true]; exact .inr (anyAtomList_of_mem ha hσ)))
      hokF hnoB (fun j x hj => by simp at hj)
  -- the value is built from the fields AS THE STACK HOLDS THEM (`ts`), which mean the reference's results
  have hlenTs : ts.length = as.length := by rw [hstkF.2.1, List.nil_append, hlenR]
  have halignT := halignF.restack hstkF.2.1 fun j w x hw hx => (hstkF.2.2 j w x hw hx).1
  have htail' : Runs (ctorTail m typed want ty c h d pts evs solF tys ts.length) stE b₁ (v, T?) st' := by
    rw [hlenTs]; exact htail
  -- the reference's fields as `runFields`: untyped by its own success; typed by the label test, `CtorFieldKindT`
  have hrunF : runFields K ρ φ false d c 0 (ctorRecBefore K d ty pts psM (hintM K ρ hint))
      (if !pts.isEmpty then psM.map some else List.replicate d.params.length none) [] as s₁ =
      some ((rs.map (·.1), msolF), sF) := by
    cases typed with
    | false => exact runFields_of_ref' href (hokF rfl)
    | true =>
      -- every field's result holds no label (the loop's carried clause: `CtxS.noRefField` and the tail's check)
      exact runFields_of_ref href fun j r hj => .inl (hlfF j r (by simpa using hj)).1
  obtain ⟨hgrT, ps, ws', rfl⟩ := ctorTail_grows htail'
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
  -- lead120 (row 155): each field AS THE STACK HOLDS IT holds no loan and no mark: the loop's carried clause (`StackOk`'s
  -- `WaitOk`, from `EvalRetLFG` at each field's run, kept across the later fields' runs)
  have hLFs : ∀ w ∈ ts, Machine.LF w := by
    intro w hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    have hjl : j < ([] ++ rs).length := by rw [← hstkF.2.1]; exact (List.getElem?_eq_some_iff.1 hj).1
    exact (hstkF.2.2 j w _ hj (List.getElem?_eq_getElem hjl)).2.2.1
  obtain ⟨res, sE', hst, hmean, hagr, hlabv, hpreE, hrelE, hkeptT, hgoalT, hTTl⟩ :=
    hT { K with Δ := ΔF } ρF φ πF m typed want ty c h d pts evs solF ts tys stE _ sF b₁ _ T? _ msolF ([] ++ rs)
      hfind hsort hseamF halignT hstkF.1 hkindF hLFs htail' (fun ht => by simpa using (hinv ht).2)
  have hpok' : pts.isEmpty ∨ paramsOk K.dm d psM := by
    cases typed with
    | true => exact hpok rfl
    | false => exact (hinv rfl).1
  have hx : runT K ρ φ st.curTail (hintM K ρ hint) (.ctor ty c h pts as) s = some (res, sE') :=
    runT_ctor_of hfl hfind hsort hpar hrunF hpok' (by simpa using hst)
  -- the tail only grows the tables; the counter of unknowns is the number of their types at both ends (WF6)
  have hgr₁ : stE.absTy.size ≤ st'.absTy.size := by
    have e1 : stE.absTy.size = stE.nextAbs := hseamF.1.inv.wf6.2.2.2.1
    have e2 : st'.absTy.size = st'.nextAbs := hpreE.inv.wf6.2.2.2.1
    rw [e1, e2]; exact hgrT.nextAbs
  have heT : Ext { K with Δ := ΔF } ρF πF stE st' ρF ΔF πF :=
    ⟨hgr₁, hgrT.nextLoan, fun σ _ => ⟨rfl, rfl⟩, fun l _ => rfl⟩
  refine ⟨⟨ρF, ΔF, πF, res, sE', heF.trans heT, hx, hmean, fun T hT _ => hagr T hT, ?_, hpreE, hrelE, ?_⟩,
    hkept₁.trans (hkeptL.trans hkeptT), Value.KindOf.of_notBorrow (fun l c' e => by cases e)⟩
  · rw [hlabv]; rfl
  · exact ⟨by rw [hgoalT, hgoalL, hgoal₁],
      -- the twelfth change: the head's clause (per-fact), the loop's (each field's run, its hint's, its push), the
      -- tail's below the exit's profile (it pops only the fields: the whole run keeps the profile, the third fact)
      (hTHd.trans' hTL).trans_below (profM_le_of_evalCore (refsLF_of_clean hec.clean) hrun) hTTl⟩

/-- **The step for a constructor application, unerased** (`StepCtor` at a constructor the table reads as neither `.any`
nor a proof). ASSUMES the seven facts F1 to F7 and the induction hypothesis. D419's excluded class (an unchecked field
embedding a `⋆` or a sealed program, handed no hint) is DERIVED since the general statement's eleventh change (lead85,
docs/31 D427): such a field takes the induction hypothesis's open case at the reference's own hint. -/
theorem stepCtor_unerased (hR : CtorRunG) (hHd : CtorHeadG) (hH : CtorHintG) (hSo : CtorSolG) (hT : CtorTailG)
    (hFK : CtorFieldKindT) (hEF : EvalExitFlagsG) (hTT : EvalTypedTyG) (hTK : TypedKeptG) (hOT : OldTyKeptM)
    (hMT : Machine.MachineTempsAll) (hcl : MachineClean) {K : RunCtx} (hc : Strict.FundCtx K)
    {φ : Future} :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (ty : String) (c : Nat) (h : Hint) (pts as : List Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.ctor ty c h pts as)
        (fun st => 0 < st.env.size ∧
          K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as)).isProof = false) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro n ih Δ ρ ty c h pts as
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh hr
    exact absurd hr (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.ctor ty c h pts as)
      (fun st => 0 < st.env.size ∧
        K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.ctor ty c h pts as)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => ctor_coreG (K := { K with Δ := Δ }) hR hHd hH hSo hT hFK hEF hTT hTK hOT hMT hcl
      ⟨hc.globals, hc.sorts⟩
      (fun k hk Δ' ρ' => ih k (by omega) Δ' ρ') st st' typed hint v T? s π hue hP.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

end Ochr.Meaning.Steps.Form.Master
