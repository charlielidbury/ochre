import Ochr.Meaning.Steps.MasterSucc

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
both sides alike, at the meaning; each earlier field value means the reference's earlier field result. -/
def CtorAlign (K : RunCtx) (ρ : Assignment) (ψ : Future) (d : IndDecl) (sol : Array (Option Value))
    (earlier : List Value) (rh : Option Rec) (msol : List (Option Sem)) (mres : List Res) : Prop :=
  sol.size = d.params.length ∧ msol.length = d.params.length ∧
  (∀ r, rh = some r → ∃ ps : List Value, sol.toList = ps.map some ∧ r = K.dm.recOf d (meanParams K ρ ψ d 0 [] ps)) ∧
  (rh = none → ∀ j : Nat, ((sol[j]?).join).isSome = ((msol[j]?).join).isSome) ∧
  (rh = none → (∀ j : Nat, j < sol.size → ((sol[j]?).join).isSome) →
    ∃ ps : List Value, sol.toList = ps.map some ∧ solved msol = meanParams K ρ ψ d 0 [] ps) ∧
  earlier.length = mres.length ∧
  ∀ (j : Nat) (w : Value) (r : Res), earlier[j]? = some w → mres[j]? = some r → meanV K ρ ψ r.2 w = r.1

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
      runParams K ρ φ d 0 [] pts s = some (psM, s₁) ∧ (typed = true → pts.isEmpty ∨ paramsOk K.dm d psM) ∧
      CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) d sol₀ [] (ctorRecBefore K d ty pts psM (hintM K ρ hint))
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
    SeamAt K ρ φ π st s → CtorAlign K ρ (fun l => φ (π l)) d sol earlier rh msol mres →
    a.valsOk (Strict.ValsP K ρ φ) → a.absBelow st.absTy.size →
    Runs (ctorHintRun m typed d sol c i earlier a) st bH fh sH →
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      Ext K ρ π st sH ρ' Δ' π' ∧ SeamAt { K with Δ := Δ' } ρ' φ π' sH s ∧ Kept st sH ∧
      hintM { K with Δ := Δ' } ρ' sH.goal = hintM K ρ st.goal ∧
      CtorAlign { K with Δ := Δ' } ρ' (fun l => φ (π' l)) d sol earlier rh msol mres ∧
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
    (msol : List (Option Sem)) (mres : List Res) (r : Res) (s₁ s₂ : MState) (b : Nat),
    fieldTerm d c i = some FT → earlier.length = i →
    CtorAlign K ρ ψ d sol earlier rh msol mres → meanV K ρ ψ r.2 w = r.1 →
    (∀ T₀, T = some T₀ → AgreeOwed K w → StrAgree K ρ T₀ r.2) →
    Runs (ctorSolStep m d.params.length FT T sol) s₁ b sol' s₂ →
    s₂ = s₁ ∧ CtorAlign K ρ ψ d sol' (earlier ++ [w]) rh (unifyTyS K.dm d.params.length FT r.2 msol) (mres ++ [r])

/-- The top frame's last temporaries are `ws`, in order. -/
def TopTempsAre (st : MState) (ws : List Value) : Prop :=
  ∃ fr, st.env[st.env.size - 1]? = some fr ∧ ws.length ≤ fr.temps.size ∧
    fr.temps.toList.drop (fr.temps.size - ws.length) = ws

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
    SeamAt K ρ φ π stE sE → CtorAlign K ρ (fun l => φ (π l)) d sol ws rh msol mres → TopTempsAre stE ws →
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

end Ochr.Meaning.Steps.Form.Master
