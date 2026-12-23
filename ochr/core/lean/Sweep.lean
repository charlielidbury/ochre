import Ochr.Examples.Registry
import Ochr.Meaning.Invalidated
import Ochr.Meaning.DecideScope
import Ochr.Meaning.Strict.Comb  -- lead162: `Term.headOnlyN` (CH01, CH02, CH03)
-- merge1 (R8, D183): `import Ochr.Meaning.Steps.JoinSegs` removed with the file (joinEnds' segments)
import SweepProbes

/-!
# `lake exe sweep`: `Good`'s read-off clauses on the checker's own states (DEV TOOLING)

Not part of the checker, of its consistency statement or of the artefact: a development probe,
as `Tests.lean` is. It checks every example and case study the build asserts
(`Registry.programs ++ Registry.caseStudies`, 2,094 verdicts) in `located` mode with
`Config.recordStates` on, so that the log holds the whole machine state at each located term of
each declaration's own code (call depth 0), on entry to its evaluation and on a successful exit
(`LogEntry.state`), and it evaluates Bool mirrors of the purely syntactic clauses of the meaning
spine's `Good` on every recorded state.

Which states. On entry, the state as recorded. On an evaluated term's exit, the state with the
term's value counted as a temporary of the top frame, at the type its evaluation returned (D104),
the spine's `MState.withTemp` (a step's result is read through it, `Good (st.withTemp v)`); a violation that only that value makes is
labelled so. A tail term's exit (`checkTail`) comes after its continuation consumed the result,
which is then in flight with no record of it: those states are counted, not checked. States at a
call depth above 0 (a callee's body, a sealed program's re-run) are not located, so not recorded:
a callee's generic call is swept in its own declaration, its instance runs are not, except by
`--deep` (`Config.recordDeep`), which records the state at every evaluation at call depth above
0, outside private copies, and checks the same clauses there (`--deep-private`: inside them too).

The clauses are those of branch `spine` at a3e22c78, with (WF8), (WF12) and (iii) restated after
this sweep's first run (spine, 2026-11-21: see each mirror) (`Ochr/Meaning/WF.lean`; the helpers in
`SState.lean`, `State.lean`, `Value.lean`, `Run.lean`; clause (iii) from `Steps/DropOne.lean`,
`lentPrefix_none_of_noop`), read there and copied here, since `spine` is not on `main`. Each mirror
quotes the statement it mirrors and says where it is weaker or stronger. No step lemma of the spine
has its `Good` conclusion proved (`Steps/WF.lean` is `sorry`'d), so every syntactic clause is one
that no step has proved preserved.

Not mirrored, because they need meanings: (WF7) (the level of a borrow type's content's meaning),
`TypedAssignment` and `Membership`. (WF5) `ArgsLoanFree` is a property of a run at a call point, not
of a state. (WF13) was deleted from `Good` (spine ffc4458e, docs/31 D32: a data value describes
itself).

Two deliberately false clauses (`planted…`) guard against a vacuous sweep: the run fails unless
both are reported.

Usage: `lake exe sweep [Block …]` (all blocks if none named), `lake exe sweep --deep [Block …]`
(the states at every call depth above 0, outside private copies; `--deep-private`: inside them
too), `lake exe sweep --probes` (the
adversarial programs of `SweepProbes.lean`, written to make clauses' premises arise), `lake exe sweep --ends`
(`--ends --probes`: from each recorded state, end each live borrow and report new unknowns and records, docs/31 D35), `lake exe
sweep --pushes [Block …]` (every temporary pushed with no stored type, at every call depth: D104), `lake exe sweep --typed
[Block …]` (`--typed-deep`: with the states at call depth above 0; docs/31 D391: what `eval`, `dropValue`, the scrutinee
accesses, `generalizeNeutral`, `scrutType`, `etaInPlace` and a world's refinement do to the OLD entries of the table of
unknowns' types, and whether a new unknown an old entry names at the end is referenced there), or `Sweep.sweep [("B", B)]` from a
file that imports this module and declares the `ochr` block `B` (a minimal program). Exit 0 iff
every real clause holds on every state, both planted clauses are violated, and every verdict is as
expected.
-/

namespace Sweep
open Ochr Ochr.Test Ochr.Surface Ochr.Registry

/-! ## The spine's helpers, copied -/

/-- `Ochr.Meaning.Site` (SState.lean): a place a borrow is lent at. -/
structure Site where
  pos : Pos
  path : List Step
  fill : Bool

/-- `Step.key` (SState.lean). -/
def stepKey : Step → Option (Nat × Nat)
  | .deref => none
  | .proj i => some (0, i)
  | .field g => some (g.ctor, g.idx)

/-- `pathKey` (SState.lean). -/
def pathKey (ψ : List Step) : List (Option (Nat × Nat)) := ψ.map stepKey

mutual
/-- `Value.sitesOf` (SState.lean), verbatim. -/
def sitesOf (l : Nat) (pos : Pos) (path : List Step) : Value → List Site
  | .loan m => if m = l then [⟨pos, path, false⟩] else []
  | .gloan m w => if m = l then [⟨pos, path, true⟩] else sitesOf l pos path w
  | .sealed t => if (Value.sealed t).hasLoan l then [⟨pos, path, true⟩] else []
  | .borrow _ w => sitesOf l pos (path ++ [.deref]) w
  | .succ w => sitesOf l pos (path ++ [.proj 0]) w
  | .ind ty c _ _ fs => sitesOfFields l pos path ty c 0 fs
  | _ => []

/-- `Value.sitesOfFields` (SState.lean), verbatim. -/
def sitesOfFields (l : Nat) (pos : Pos) (path : List Step) (ty : String) (c : Nat) :
    Nat → List Value → List Site
  | _, [] => []
  | i, w :: ws => sitesOf l pos (path ++ [.field ⟨ty, c, i, ""⟩]) w ++ sitesOfFields l pos path ty c (i + 1) ws
end

/-- `Env.sitesOf` (SState.lean): the sites of the borrow `l` in Ω. -/
def envSitesOf (env : Env) (l : Nat) : List Site :=
  (allPos env).flatMap fun p => sitesOf l p [] (valAt env p)

mutual
/-- `Value.outerLoans` (WF.lean), verbatim. -/
def outerLoans : Value → List Nat
  | .loan l => [l]
  | .succ w | .tRef w | .borrow _ w | .gloan _ w => outerLoans w
  | .tEq A a b => outerLoans A ++ outerLoans a ++ outerLoans b
  | .clo cs _ _ | .tPi cs _ _ => outerLoansList cs
  | .ind _ _ _ ps fs => outerLoansList ps ++ outerLoansList fs
  | .tInd _ fs => outerLoansList fs
  | _ => []

/-- `Value.outerLoansList` (WF.lean), verbatim. -/
def outerLoansList : List Value → List Nat
  | [] => []
  | v :: vs => outerLoans v ++ outerLoansList vs
end

/-- `Value.badCapture` (WF.lean), verbatim. -/
def badCapture : Value → Bool
  | .clo cs _ _ | .tPi cs _ _ => cs.any fun c => c.hasBorrow || c.hasHole
  | .sealed t => !t.freeVars.isEmpty
  | _ => false

/-- `Value.bareCtor` (Value.lean), verbatim. -/
def bareCtor (Γ : List IndDecl) : Value → Bool
  | .ind ty _ _ [] _ => match Γ.find? (·.name == ty) with | some d => !d.params.isEmpty | none => false
  | _ => false

/-- `Env.shape` (State.lean). -/
def shape (env : Env) (p : Pos) : Option Nat :=
  match valAt env p with
  | .borrow l _ => some l
  | _ => none

/-! ## Reading a state -/

/-- The labels `Value.holdsBorrow` can find in a value (through borrows and `S`): every `l` with
`v.holdsBorrow l = true` is among them. -/
def borrowLabels : Value → List Nat
  | .borrow m w => m :: borrowLabels w
  | .succ w => borrowLabels w
  | _ => []

/-- Exactly the `l` with `liveLoan env l = true` (main's `liveLoan`, `Obs.lean`), without repeats.
The spine's `SState.liveLabels` are the labels of the shape (a borrow at the top of a position);
under (WF1) the two agree. -/
def liveLabels (env : Env) : List Nat :=
  ((allPos env).flatMap fun p => borrowLabels (valAt env p)).eraseDups.filter (liveLoan env)

/-- Every site of every live borrow, with its label. -/
def liveSites (env : Env) : List (Nat × Site) :=
  (liveLabels env).flatMap fun l => (envSitesOf env l).map (l, ·)

/-- `Env.values` (WF.lean), with each value's position. -/
def posVals (env : Env) : List (Pos × Value) := (allPos env).map fun p => (p, valAt env p)

/-- Every binding of every frame, `(f, i, b)`: what `st.env[f]?.bind (·.binds[i]?) = some b` ranges over. -/
def bindings (env : Env) : List (Nat × Nat × Binding) :=
  (List.range env.size).flatMap fun f =>
    let bs := env[f]!.binds
    (List.range bs.size).map fun i => (f, i, bs[i]!)

def posName (env : Env) : Pos → String
  | .bind f i => s!"{env[f]!.binds[i]!.hint.name} (binding {f}.{i})"
  | .temp f i => s!"temporary {f}.{i}"

def posKind : Pos → String
  | .bind .. => "a binding"
  | .temp .. => "a temporary"

def clip (s : String) (n : Nat := 240) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- What a site is: the value `follow` finds at its path (a mark, a sealed program, a loan). -/
def siteForm (env : Env) (x : Site) : String :=
  match (valAt env x.pos).follow x.path with
  | some (.gloan ..) => "a mark"
  | some (.sealed _) => "a sealed fill"
  | some (.loan _) => "a loan"
  | some v => s!"`{clip v.pp 40}`"
  | none => "(no value at its path)"

def ppPath (ψ : List Step) : String :=
  if ψ.isEmpty then "the whole position" else
  "".intercalate (ψ.map fun | .deref => "*" | .proj i => s!".{i}" | .field g => s!".{g.ctor}:{g.idx}")

/-- The state, printed: every frame's bindings (name, stored or deferred type, value) and
temporaries, the unknowns' types, the goal, the records, the live borrows. -/
def ppState (st : MState) : String := Id.run do
  let mut out : Array String := #[]
  for h : f in [0:st.env.size] do
    let fr := st.env[f]
    out := out.push s!"  frame {f}:"
    for h : i in [0:fr.binds.size] do
      let b := fr.binds[i]
      let ty := match b.ty, b.lazyTy with
        | some T, _ => clip T.pp 120
        | none, some (P, ws, j) => s!"(deferred: param {j} of {clip P.pp 80} at {clip (", ".intercalate (ws.map Value.pp)) 80})"
        | none, none => "(no type)"
      out := out.push s!"    {i} {b.hint.name} : {ty} = {clip b.val.pp}"
    for h : i in [0:fr.temps.size] do
      let ty := match fr.tempTys[i]? with
        | some (some T) => clip T.pp 120
        | some none => "(no type)"
        | none => "(no entry in tempTys)"
      out := out.push s!"    t{i} : {ty} = {clip fr.temps[i].pp}"
  let tys := (List.range st.absTy.size).map fun σ => s!"σ{σ} : {clip st.absTy[σ]!.pp 80}"
  out := out.push s!"  unknowns: {clip (", ".intercalate tys) 1200}"
  out := out.push s!"  goal: {match st.goal with | some G => clip G.pp | none => "none"}"
  out := out.push s!"  generalisation records: {clip (", ".intercalate (st.neutrals.map fun (n, σ) => s!"{n.pp} := σ{σ}")) 600}"
  out := out.push s!"  η records: {clip (", ".intercalate (st.etaRefs.map fun (σ, v) => s!"σ{σ} := {v.pp}")) 600}"
  out := out.push s!"  live borrows: {liveLabels st.env}; nextLoan {st.nextLoan}, nextAbs {st.nextAbs}; privateDepth {st.privateDepth}, typing {st.typing}"
  pure ("\n".intercalate out.toList)

/-! ## Clauses -/

/-- A violation in one state: its kind (what the report groups by) and where in the state. -/
structure Viol where
  kind : String
  detail : String

/-- A clause: its name, whether it is planted (deliberately false), the premises counted (states
where the clause has something to say), and its check, which lists the violations in a state. -/
structure Clause where
  name : String
  planted : Bool := false
  /-- A report (the slice): its cases are listed with their smallest programs, and it never fails
  the sweep (neither when it has cases nor when it has none). -/
  report : Bool := false
  premises : List (String × (MState → Bool)) := []
  check : MState → List Viol

/-! ### (i) (WF11): types and records hold no loan -/

/-- A loan or a lent mark: `(∃ l, v.hasLoan l = true) ↔ v.anyAtom isLoanAtom = true`, since main's
`Value.hasLoan l v` is `v.anyAtom fun | .loan m | .gloan m _ => m == l | _ => false` (Basic.lean). -/
def isLoanAtom : Value → Bool
  | .loan _ | .gloan _ _ => true
  | _ => false

def loanForm (v : Value) : String :=
  if v.anyAtom (fun | .loan _ => true | _ => false) then "a loan" else "a lent mark"

/-- The types and records (WF11) ranges over, each with what it is and where: every binding's
stored type, its deferred type's Π-type and arguments, every unknown's type, the goal, every
generalisation record's program and every η record's value. -/
def typesAndRecords (st : MState) : List (String × String × Value) :=
  ((bindings st.env).flatMap fun (f, i, b) =>
    (match b.ty with | some T => [("a stored type", s!"{b.hint.name} (binding {f}.{i})", T)] | none => []) ++
    (match b.lazyTy with
      | some (P, ws, _) => ("a deferred type", s!"{b.hint.name} (binding {f}.{i})", P) ::
          ws.map fun w => ("a deferred type's argument", s!"{b.hint.name} (binding {f}.{i})", w)
      | none => [])) ++
  ((List.range st.absTy.size).map fun σ => ("the type of an unknown", s!"σ{σ}", st.absTy[σ]!)) ++
  (match st.goal with | some G => [("the goal", "", G)] | none => []) ++
  (st.neutrals.map fun (n, σ) => ("a generalisation record", s!":= σ{σ}", n)) ++
  (st.etaRefs.map fun (σ, v) => ("an η record", s!"σ{σ} :=", v))

/-- A type that mentions a run-time value: an unknown, data, a sealed program, a function (not
only type formers). -/
def isValueAtom : Value → Bool
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => false
  | _ => true

/-- (WF11), mirrored EXACTLY (the same five conjuncts over the same ranges; `∀ l, T.hasLoan l = false`
is `!T.anyAtom isLoanAtom`):
```
def WF11 (st : MState) : Prop :=
  (∀ (f i : Nat) (b : Binding), st.env[f]?.bind (fun fr => fr.binds[i]?) = some b →
    (∀ T, b.ty = some T → ∀ l, T.hasLoan l = false) ∧
    (∀ P ws j, b.lazyTy = some (P, ws, j) → ∀ l, P.hasLoan l = false ∧ ∀ w ∈ ws, w.hasLoan l = false)) ∧
  (∀ T ∈ st.absTy.toList, ∀ l, T.hasLoan l = false) ∧
  (∀ G, st.goal = some G → ∀ l, G.hasLoan l = false) ∧
  (∀ n σ, (n, σ) ∈ st.neutrals → ∀ l, n.hasLoan l = false) ∧
  (∀ σ v, (σ, v) ∈ st.etaRefs → ∀ l, v.hasLoan l = false)
``` -/
def wf11 : Clause where
  name := "(i) (WF11) no stored type, type of an unknown, goal or record holds a loan or a lent mark"
  premises := [
    ("a type (stored, deferred, an unknown's, the goal) mentions a run-time value", fun st =>
      (typesAndRecords st).any fun (c, _, v) => !c.endsWith "record" && v.anyAtom isValueAtom),
    ("... and a borrow is live", fun st =>
      !(liveLabels st.env).isEmpty &&
      (typesAndRecords st).any fun (c, _, v) => !c.endsWith "record" && v.anyAtom isValueAtom),
    ("a generalisation or η record is in force", fun st => !st.neutrals.isEmpty || !st.etaRefs.isEmpty)]
  check st := (typesAndRecords st).filterMap fun (c, w, v) =>
    if v.anyAtom isLoanAtom then some ⟨s!"{c} holds {loanForm v}", s!"{c} {w}: {clip v.pp}"⟩ else none

/-! ### (ii) (WF12): at a live fill, nothing else is lent -/

/-- (WF12), mirrored (restated a second time, docs/31 D39, after main's D93 made
`LentUnder.TwoParts` accepted: two live borrows filled at one place):
```
def WF12 (env : Env) : Prop :=
  ∀ k l, liveLoan env k = true → liveLoan env l = true →
    ∀ x ∈ Env.sitesOf env k, x.fill = true → ∀ y ∈ Env.sitesOf env l, y.pos = x.pos →
      (pathKey x.path).isPrefixOf (pathKey y.path) = true →
      ∃ z ∈ Env.sitesOf env l, z.pos = x.pos ∧ pathKey z.path = pathKey x.path ∧ z.fill = true
```
Under a live fill only borrows filled there. The labels range over `liveLabels env`. The D33 form
("no other live borrow is lent at the fill's path or below") is kept as a premise, counted. -/
def wf12Viols (env : Env) : List Viol := Id.run do
  let live := (liveLabels env).map fun l => (l, envSitesOf env l)
  let mut out : Array Viol := #[]
  for (k, xs) in live do
    for x in xs do
      if x.fill then
        for (l, ys) in live do
          for y in ys do
            if y.pos == x.pos && (pathKey x.path).isPrefixOf (pathKey y.path) then
              unless ys.any (fun z => z.pos == x.pos && pathKey z.path == pathKey x.path && z.fill) do
                out := out.push ⟨s!"{siteForm env y} of a live borrow at or under {siteForm env x} of another, not filled there, at {posKind x.pos}",
                  s!"{posName env x.pos}: borrow {k}'s fill at {ppPath x.path}, borrow {l}'s site at {ppPath y.path}"⟩
  pure out.toList

/-- The D33 form's violations (another live borrow with any site at or under a live fill). -/
def wf12D33 (env : Env) : Bool :=
  let ss := liveSites env
  ss.any fun (k, x) => x.fill && ss.any fun (l, y) => l != k && y.pos == x.pos && (pathKey x.path).isPrefixOf (pathKey y.path)

def wf12 : Clause where
  name := "(ii) (WF12) under a live fill, only borrows filled at its path"
  premises := [
    ("a live fill exists", fun st => (liveSites st.env).any (·.2.fill)),
    ("(the D33 form's violation) another live borrow has a site at or under a live fill", fun st => wf12D33 st.env),
    ("another live borrow has a site at the same position as a live fill", fun st =>
      let ss := liveSites st.env
      ss.any fun (k, x) => x.fill && ss.any fun (l, y) => l != k && y.pos == x.pos)]
  check st := wf12Viols st.env

/-! ### (WF14), formerly (iii): no live fill above a moved part (`lentPrefix_none_of_noop`) -/

mutual
/-- The paths `ψ` of a value at which `Value.follow` gives `⊥` (`false`) or `⋆` (`true`), at their
canonical steps (`*` into a borrow, `.0` into `S`, `.field ⟨ty, c, i, ""⟩` into a constructor value,
as `sitesOf` writes them): every path `follow` sends to `⊥` or `⋆` has the `pathKey` of one of
these, or extends a `⋆` one inside the `⋆` (whose further prefixes hold no site). `direct` says no
mark was passed at this very path: `follow ψ` returns the mark there, not its content, so
`lent_k ⊥` is not a `⊥` part; but `follow` steps through a mark into `⋆` (`stepV`), so `lent_k ⋆`
at `ψ` gives the `⋆` part `ψ ++ [.0]`, whose strict prefix `ψ` carries the mark. -/
def noopParts : Value → List Step → Bool → List (List Step × Bool)
  | .bot, ψ, d => if d then [(ψ, false)] else []
  | .proof, ψ, d => if d then [(ψ, true)] else [(ψ ++ [.proj 0], true)]
  | .gloan _ w, ψ, _ => noopParts w ψ false
  | .borrow _ w, ψ, _ => noopParts w (ψ ++ [.deref]) true
  | .succ w, ψ, _ => noopParts w (ψ ++ [.proj 0]) true
  | .ind ty c _ _ fs, ψ, _ => noopPartsFields ty c ψ 0 fs
  | _, _, _ => []

def noopPartsFields (ty : String) (c : Nat) (ψ : List Step) : Nat → List Value → List (List Step × Bool)
  | _, [] => []
  | i, w :: ws => noopParts w (ψ ++ [.field ⟨ty, c, i, ""⟩]) true ++ noopPartsFields ty c ψ (i + 1) ws
end

/-- `lentPrefix` (Run.lean) on the state the relation makes of `env` (its sites `Env.sitesOf`, its
live labels the live borrows): the shortest strict prefix of `steps` at which a live label has a
site at `pos`, with that label and site.
```
def lentPrefix (s : SState) (pos : Pos) (steps : List Step) : Option (List Step) :=
  ((List.range steps.length).map steps.take).find? fun ψ =>
    s.liveLabels.any (s.reached pos fun ψ' => pathKey ψ' == pathKey ψ)
``` -/
def lentPrefix (ss : List (Nat × Site)) (pos : Pos) (steps : List Step) : Option (List Step × Nat × Site) :=
  ((List.range steps.length).map steps.take).findSome? fun ψ =>
    (ss.find? fun (_, x) => x.pos == pos && pathKey x.path == pathKey ψ).map fun (l, x) => (ψ, l, x)

/-- (WF14) (`WF.lean`, docs/31 D43), first swept as clause (iii), the conclusion of
`lentPrefix_none_of_noop` (Steps/DropOne.lean) made a state clause; the Lean clause is this mirror's
form exactly (strict prefixes by `pathKey`, at every path `follow` sends to `⊥`): at every `⊥` part of every position, no live borrow has a site at a strict prefix.
```
theorem lentPrefix_none_of_noop (st : MState) (s : SState) (π : Nat → Nat) (q : Place) (pos : Pos)
    (hg : Good K.dm K.M K.Γ ρ st) (hs : Rel K ρ φ π st s) (hpos : resolve s q = some (pos, q.steps.2))
    (hnoop : (valAt st.env pos).follow q.steps.2 = some .bot) :
    lentPrefix s pos q.steps.2 = none
```
Restated from the first run's form, which also asked it at `⋆` parts and was refuted there (a place
lent whole keeps its proof field under the mark); the `⋆` parts under a live borrow's site are now
counted as a premise. STRONGER than the theorem: asked at every `⊥` part of every position (bindings and
temporaries), where the theorem asks it only at the places the join drops (`resolve s q`, a place
some arm moves). The relation's `sites` and holders clauses identify `s.lent` with `Env.sitesOf`
and `s.liveLabels` with the live borrows, which is what this reads. A loan or a sealed fill can
only be a site at a strict prefix of an existing path if `follow` went through it, which it never
does, so every violation is at a mark (`lent_k`). -/
def noopViols (env : Env) : List Viol := Id.run do
  let ss := liveSites env
  let mut out : Array Viol := #[]
  for (p, v) in posVals env do
    for (ψ, prf) in noopParts v [] true do
      if prf then continue
      if let some (pre, l, x) := lentPrefix ss p ψ then
        out := out.push ⟨s!"a {if prf then "⋆" else "⊥"} part strictly under {siteForm env x} of a live borrow, at {posKind p}",
          s!"{posName env p}: the part at {ppPath ψ}, borrow {l}'s site at {ppPath pre}"⟩
  pure out.toList

def noopClause : Clause where
  name := "(WF14) no live fill sits above a moved part"
  premises := [
    ("(not a violation since the restatement) a ⋆ part lies strictly under a live borrow's site", fun st =>
      let ss := liveSites st.env
      (posVals st.env).any fun (p, v) =>
        (noopParts v [] true).any fun (ψ, prf) => prf && (lentPrefix ss p ψ).isSome),
    ("a ⊥ part lies at a position holding a live fill (moved under or beside one)", fun st =>
      let ss := liveSites st.env
      (posVals st.env).any fun (p, v) =>
        ss.any (fun (_, x) => x.fill && x.pos == p) && (noopParts v [] true).any (!·.2)),
    ("a ⋆ part lies at a position holding a live fill", fun st =>
      let ss := liveSites st.env
      (posVals st.env).any fun (p, v) =>
        ss.any (fun (_, x) => x.fill && x.pos == p) && (noopParts v [] true).any (·.2)),
    ("a ⊥ or ⋆ part lies strictly under a mark of any label, live or not", fun st =>
      (posVals st.env).any fun (_, v) =>
        v.anyAtom fun | .gloan _ w => !(noopParts w [] false).isEmpty | _ => false),
    ("(not covered by the clause) a live borrow's mark directly over ⊥", fun st =>
      let live := liveLabels st.env
      (posVals st.env).any fun (_, v) => v.anyAtom fun | .gloan k .bot => live.contains k | _ => false)]
  check st := noopViols st.env

/-! ### The other syntactic clauses of `Good` -/

/-- (WF1), mirrored EXACTLY:
```
def WF1 (env : Env) : Prop :=
  (∀ p ∈ allPos env, match valAt env p with
    | .borrow _ w => ¬ w.hasBorrow
    | v => ¬ v.hasBorrow) ∧
  ∀ p ∈ allPos env, ∀ q ∈ allPos env, ∀ l, Env.shape env p = some l → Env.shape env q = some l → p = q
``` -/
def wf1 : Clause where
  name := "(WF1) a borrow is a whole position's value, and each label has at most one"
  check st :=
    let env := st.env
    let ps := allPos env
    (ps.filterMap fun p => match valAt env p with
      | .borrow _ w => if w.hasBorrow then some ⟨s!"a borrow inside a borrow's content, at {posKind p}", posName env p⟩ else none
      | v => if v.hasBorrow then some ⟨s!"a borrow inside a value, at {posKind p}", posName env p⟩ else none) ++
    (ps.flatMap fun p => ps.filterMap fun q =>
      match shape env p, shape env q with
      | some l, some l' => if l == l' && !(p == q) then some ⟨"two borrows of one label", s!"borrow {l} at {posName env p} and {posName env q}"⟩ else none
      | _, _ => none)

/-- (WF2), mirrored EXACTLY (`count l ≤ 1` checked for every label that occurs):
```
def WF2 (env : Env) : Prop :=
  (∀ v ∈ Env.values env, ∀ l ∈ v.outerLoans, liveLoan env l = true) ∧
  ∀ l, ((Env.values env).flatMap Value.outerLoans).count l ≤ 1
``` -/
def wf2 : Clause where
  name := "(WF2) every loan outside a sealed program is live and occurs once"
  check st :=
    let env := st.env
    let all := (posVals env).flatMap fun (_, v) => outerLoans v
    ((posVals env).flatMap fun (p, v) => (outerLoans v).filterMap fun l =>
      if liveLoan env l then none else some ⟨s!"a loan of an ended borrow, at {posKind p}", s!"loan {l} in {posName env p}"⟩) ++
    (all.eraseDups.filterMap fun l =>
      if all.count l ≤ 1 then none else some ⟨"a loan occurring twice", s!"loan {l}, {all.count l} times"⟩)

/-- (WF3), mirrored EXACTLY: the relation has finitely many pairs, so it is well-founded iff it has
no cycle, which the fixpoint below decides (a label is accessible once every label under it is).
```
def loanUnder (env : Env) (l m : Nat) : Prop :=
  ∃ p ∈ allPos env, ∃ w, valAt env p = .borrow m w ∧ l ∈ w.loans
def WF3 (env : Env) : Prop := WellFounded (loanUnder env)
``` -/
def wf3 : Clause where
  name := "(WF3) \"a loan of l lies in borrow m's content\" is acyclic"
  check st := Id.run do
    let edges := (posVals st.env).flatMap fun (_, v) => match v with
      | .borrow m w => w.loans.eraseDups.map fun l => (l, m)
      | _ => []
    let nodes := (edges.flatMap fun (l, m) => [l, m]).eraseDups
    let mut acc : List Nat := []
    for _ in [0:nodes.length + 1] do
      acc := nodes.filter fun x => edges.all fun (y, x') => x' != x || acc.contains y
    let bad := nodes.filter (!acc.contains ·)
    if bad.isEmpty then return [] else return [⟨"a cycle of loans under borrows", s!"labels {bad}"⟩]

/-- (WF4), mirrored EXACTLY:
```
def WF4 (env : Env) : Prop := ∀ v ∈ Env.values env, ¬ v.anyAtom Value.badCapture
``` -/
def wf4 : Clause where
  name := "(WF4) closures capture no borrow and no ⊥; sealed programs are closed"
  check st := (posVals st.env).filterMap fun (p, v) =>
    if v.anyAtom badCapture then some ⟨s!"a bad capture or an open sealed program, at {posKind p}", posName st.env p⟩ else none

def absAbove (n : Nat) (v : Value) : Bool := v.anyAtom fun | .abs σ => σ ≥ n | _ => false

/-- (WF6), mirrored (`∀ σ, v.hasAbs σ → σ < n` is `!absAbove n v`):
```
def WF6 (st : MState) : Prop :=
  (∀ σ, st.Refd σ → σ < st.absTy.size) ∧
  (∀ T ∈ st.absTy.toList, ∀ σ, T.hasAbs σ → σ < st.absTy.size) ∧
  (∀ σ r, (σ, r) ∈ st.refs → σ < st.absTy.size ∧ ∀ τ, r.hasAbs τ → τ < st.absTy.size) ∧
  st.absTy.size = st.nextAbs ∧
  ∀ v ∈ Env.values st.env, ∀ l ∈ v.loans, l < st.nextLoan
```
`MState.Refd` is mirrored by the places it reads (values of Ω, stored and deferred types, the goal,
the generalisation and η records, each with its own unknown), its last case (the types of
referenced unknowns) by the second part, which asks it of every unknown's type: so the mirror is
exact. The counter conjunct was `≤` at a3e22c78; the spine made it `=` (a fresh unknown is named
by the counter and typed at index `absTy.size`, `Regress/GenNeutralContent.lean`). The first part
was "every unknown in a value of Ω" and the third "in the goal" until the spine's FreshBound
(2026-11-21: a record naming the counter, `Regress/FreshBound.lean`). -/
def wf6 : Clause where
  name := "(WF6) names: every unknown has a type, every name is below its counter"
  check st :=
    let n := st.absTy.size
    let a := absAbove n
    ((posVals st.env).filterMap fun (p, v) => if a v then some ⟨"an unknown without a type, in Ω", posName st.env p⟩ else none) ++
    ((bindings st.env).filterMap fun (_, _, b) =>
      if (b.ty.map a).getD false then some ⟨"an unknown without a type, in a stored type", b.hint.name⟩ else none) ++
    ((bindings st.env).filterMap fun (_, _, b) =>
      if (match b.lazyTy with | some (P, ws, _) => a P || ws.any a | none => false) then
        some ⟨"an unknown without a type, in a deferred type", b.hint.name⟩ else none) ++
    (st.absTy.toList.filterMap fun T => if a T then some ⟨"an unknown without a type, in an unknown's type", clip T.pp⟩ else none) ++
    (match st.goal with | some G => if a G then [⟨"an unknown without a type, in the goal", clip G.pp⟩] else [] | none => []) ++
    (st.neutrals.filterMap fun (v, σ) => if a v || σ ≥ n then some ⟨"an unknown without a type, in a generalisation record", s!"{clip v.pp} := σ{σ}"⟩ else none) ++
    (st.etaRefs.filterMap fun (σ, v) => if a v || σ ≥ n then some ⟨"an unknown without a type, in an η record", s!"σ{σ} := {clip v.pp}"⟩ else none) ++
    (st.refs.filterMap fun (σ, v) => if a v || σ ≥ n then some ⟨"an unknown without a type, in a refinement", s!"σ{σ} := {clip v.pp}"⟩ else none) ++
    (if n = st.nextAbs then [] else [⟨"the counter of unknowns is not the number typed", s!"{n} typed, counter {st.nextAbs}"⟩]) ++
    ((posVals st.env).flatMap fun (p, v) => v.loans.filterMap fun l =>
      if l < st.nextLoan then none else some ⟨"a label at or above the counter", s!"{l} in {posName st.env p}"⟩)

/-- `Value.isRefV` (WF.lean), verbatim. -/
def isRefV : Value → Bool
  | .tRef _ => true
  | _ => false

/-- `Value.refMisplaced` (WF.lean), verbatim. -/
def refMisplaced (v : Value) : Bool := v.anyAtom fun
  | .tRef A => isRefV A
  | .tInd _ ps => ps.any isRefV
  | .ind _ _ _ ps _ => ps.any isRefV
  | .tEq A a b => isRefV A || isRefV a || isRefV b
  | _ => false

/-- (WF8), mirrored EXACTLY:
```
def WF8 (st : MState) : Prop :=
  (∀ v ∈ Env.values st.env, v.refMisplaced = false) ∧
  (∀ (f i : Nat) (b : Binding), st.env[f]?.bind (fun fr => fr.binds[i]?) = some b →
    ∀ T : Value, b.ty = some T → T.refMisplaced = false) ∧
  (∀ T ∈ st.absTy.toList, T.refMisplaced = false) ∧
  (∀ G, st.goal = some G → G.refMisplaced = false)
```
Restated from the first run's form ("& only at the top of a declared type", false at a borrow type
in flight and at a stuck block's function, both with `&` at the top of a type); the old form's
violations are counted as a premise. -/
def refTopOk (T : Value) : Bool := match T with | .tRef A => !A.typeHasRef | T => !T.typeHasRef

def wf8 : Clause where
  name := "(WF8) & applied to no borrow type, and never inside a data type or an equation"
  premises := [
    ("(not a violation since the restatement) a borrow type inside a value, or not at the top of a stored type, an unknown's type or the goal", fun st =>
      (posVals st.env).any (fun (_, v) => v.typeHasRef) ||
      (bindings st.env).any (fun (_, _, b) => match b.ty with | some T => !refTopOk T | none => false) ||
      st.absTy.toList.any (!refTopOk ·) ||
      (match st.goal with | some G => !refTopOk G | none => false))]
  check st :=
    ((posVals st.env).filterMap fun (p, v) => if refMisplaced v then some ⟨s!"a borrow type out of place inside a value, at {posKind p}", s!"{posName st.env p}: {clip v.pp}"⟩ else none) ++
    ((bindings st.env).filterMap fun (f, i, b) => match b.ty with
      | some T => if refMisplaced T then some ⟨"a borrow type out of place in a stored type", s!"{b.hint.name} (binding {f}.{i}): {clip T.pp}"⟩ else none
      | none => none) ++
    (st.absTy.toList.filterMap fun T => if refMisplaced T then some ⟨"a borrow type out of place in an unknown's type", clip T.pp⟩ else none) ++
    (match st.goal with | some G => if refMisplaced G then [⟨"a borrow type out of place in the goal", clip G.pp⟩] else [] | none => [])

/-- (WF9), mirrored EXACTLY: `MState.posTyM … st p` is `some` exactly at a binding with a stored
type or a deferred one (State.lean: `some T, _ => some …`, `none, some (P, ws, j) => some …`,
`none, none => none`, a temporary `none`), whatever the meanings.
```
def WF9 (ρ : Assignment) (st : MState) : Prop :=
  ∀ p ∈ allPos st.env, (valAt st.env p).outerLoans ≠ [] → ∃ T, MState.posTyM dm C Γ ρ st p = some T
``` -/
def wf9 : Clause where
  name := "(WF9) a loan outside a sealed program sits at a typed position"
  check st := (posVals st.env).filterMap fun (p, v) =>
    if (outerLoans v).isEmpty then none else
    let typed := match p with
      | .bind f i => match st.env[f]?.bind (·.binds[i]?) with
        | some b => b.ty.isSome || b.lazyTy.isSome
        | none => false
      | .temp .. => false
    if typed then none else some ⟨s!"a loan at an untyped {match p with | .bind .. => "binding" | .temp .. => "temporary"}",
      s!"{posName st.env p} = {clip v.pp}"⟩

/-- (WF10), mirrored EXACTLY, reading the model's declarations `Γ` as the state's `inds`:
```
def WF10 (st : MState) : Prop := ∀ v ∈ Env.values st.env, v.anyAtom (Value.bareCtor Γ) = false
``` -/
def wf10 : Clause where
  name := "(WF10) every constructor value records its parameters"
  check st := (posVals st.env).filterMap fun (p, v) =>
    if v.anyAtom (bareCtor st.inds) then some ⟨s!"a constructor value without its parameters, at {posKind p}", posName st.env p⟩ else none

/-! ### (WF16), first (H): sealed programs read no hint at their tails (`mean_updAt_botS`, docs/31 D45, D47) -/

mutual
/-- `Term.tailHintFree` (`HintIndep.lean`), mirrored EXACTLY. -/
def tailHintFree (Γ : List IndDecl) : Term → Bool
  | .letIn _ _ w => tailHintFree Γ w
  | .seq _ w => tailHintFree Γ w
  | .matchNat _ z u => tailHintFree Γ z && tailHintFree Γ u
  | .matchInd _ _ arms => armsHintFree Γ arms
  | .ctor ty _ _ ps _ =>
    !ps.isEmpty || (match Γ.find? (·.name == ty) with | some d => d.params.isEmpty | none => true)
  -- docs/31 D396 (the model's eleventh change): a value the reference tests at the hint reads it (`Value.hintTested`)
  | .val v => topHintFree Γ v && !(match v with
      | .proof | .sealed _ => true
      | _ => false)
  | .prim n [.place _] => n == "peek" || n == "clone"
  | .prim _ _ => false
  | _ => true

def armsHintFree (Γ : List IndDecl) : List (Hint × Term) → Bool
  | [] => true
  | (_, t) :: rest => tailHintFree Γ t && armsHintFree Γ rest

/-- `Value.topHintFree`, mirrored EXACTLY. -/
def topHintFree (Γ : List IndDecl) : Value → Bool
  | .borrow _ w => topHintFree Γ w
  | .gloan _ w => topHintFree Γ w
  | .sealed t => tailHintFree Γ t
  | .ind ty _ _ [] _ => (match Γ.find? (·.name == ty) with | some d => d.params.isEmpty | none => true)
  | _ => true
end

/-- (H): no sealed program anywhere in Ω (inside sealed programs and code included) reads the hint
at a tail: `∀ v ∈ Env.values st.env, v.anyAtom (fun a => a.isSealed && !a.topHintFree Γ) = false`,
what the write of `⊥` with sealed siblings needs (`botWrite_hyps`). (WF16) in `WF.lean`, exactly. -/
def hintFreeSealed : Clause where
  name := "(WF16) every sealed program in Ω reads no hint at its tails"
  premises := [
    ("a sealed program in Ω", fun st => (posVals st.env).any fun (_, v) =>
      v.anyAtom fun | .sealed _ => true | _ => false),
    ("a sealed program in a constructor value's field", fun st => (posVals st.env).any fun (_, v) =>
      v.anyAtom fun | .ind _ _ _ _ fs => fs.any (fun | .sealed _ => true | _ => false) | _ => false)]
  check st := (posVals st.env).filterMap fun (p, v) =>
    if v.anyAtom (fun a => match a with | .sealed _ => !topHintFree st.inds a | _ => false) then
      some ⟨s!"a sealed program whose tail reads the hint, at {posKind p}", s!"{posName st.env p} = {clip v.pp}"⟩
    else none

/-! ### (WF15), first (RD): no loan or mark in a recorded reading (`sealed_loanFree`; docs/31 D46) -/

/-- (WF15) (`WF.lean`, as `∀ v ∈ values, ∀ l, v.anyAtom (Value.rdLoan l) = false`, which is this
for every label at once): no closure or Π-type anywhere in Ω (inside sealed programs and code included) records a
declared type (`rd`, D82) holding a loan or a mark. `Value.loans` (the checker's) does not collect
them and `Value.hasLoan` (an `anyAtom`) does, so without it a sealed program can have a site
(`sitesOf`, by `hasLoan`) that no live-loan scan (`liveLoansIn`, by `loans`) sees. -/
def readingsLoanFree : Clause where
  name := "(WF15) no recorded reading holds a loan or a mark"
  premises := [
    ("a closure or Π-type with a recorded reading", fun st => (posVals st.env).any fun (_, v) =>
      v.anyAtom fun | .clo _ _ rd | .tPi _ _ rd => !rd.isEmpty | _ => false)]
  check st := (posVals st.env).filterMap fun (p, v) =>
    let bad : Value → Bool := fun
      | .clo _ _ rd | .tPi _ _ rd => rd.any fun (_, T) => T.anyAtom fun | .loan _ | .gloan _ _ => true | _ => false
      | _ => false
    if v.anyAtom bad then some ⟨s!"a recorded reading holding a loan or mark, at {posKind p}", s!"{posName st.env p} = {clip v.pp}"⟩
    else none

/-! ### Planted: deliberately false, to show the sweep is not vacuous -/

/-! ### Candidates for `movedPlace`'s exits (not yet clauses of `Good`; spine, 2026-11-21)

`movedPlace` re-roots a place the join drops to its parent when the parent holds nothing it can
refine (`MovedPlace.exit_abs`, `exit_sealed`, `exit_other`). The proof needs the parent to hold
`⊥`, `⋆`, or an unknown of the parent's declared inductive type. These clauses test the facts that
would give it, on the states recorded. -/

/-- The labels of marks outside sealed programs and code (as `outerLoans` walks). -/
def outerMarks : Value → List Nat
  | .gloan l w => l :: outerMarks w
  | .succ w | .tRef w | .borrow _ w => outerMarks w
  | .ind _ _ _ ps fs => (ps.attach.flatMap fun ⟨v, _⟩ => outerMarks v) ++ (fs.attach.flatMap fun ⟨v, _⟩ => outerMarks v)
  | _ => []

/-- (M) Every mark outside a sealed program is of a live borrow ([End] removes its marks). -/
def marksLive : Clause where
  name := "(M, candidate) every mark outside a sealed program is of a live borrow"
  premises := [("a mark exists", fun st => (posVals st.env).any fun (_, v) => !(outerMarks v).isEmpty)]
  check st := (posVals st.env).flatMap fun (p, v) => (outerMarks v).filterMap fun l =>
    if liveLoan st.env l then none else some ⟨"a mark of an ended borrow", s!"{posName st.env p}: lent_{l}"⟩

/-- The head of an inductive type value. -/
def indHead? : Value → Option String
  | .tInd n _ => some n
  | _ => none

/-- (U) An unknown has its holder's declared inductive type: at a binding whose stored type is an
inductive `D(…)` and whose value is an unknown `σ`, `σ`'s type is `D(…)`; and an unknown that is a
field of a constructor value whose declared field type is written `E(…)` has a type `E(…)`. -/
def unknownTyped : Clause where
  name := "(U, candidate) an unknown has its holder's declared inductive type"
  premises := [
    ("a binding of an inductive type holds an unknown", fun st => (bindings st.env).any fun (_, _, b) =>
      (match b.ty with | some (.tInd _ _) => true | _ => false) && (match b.val with | .abs _ => true | _ => false)),
    ("a constructor field declared `E(…)` holds an unknown", fun st => (posVals st.env).any fun (_, v) =>
      v.anyAtom fun
        | .ind ty c _ _ fs => match st.inds.find? (·.name == ty) with
          | some d => match d.ctors[c]? with
            | some (_, flds) => (fs.zip flds).any fun (w, (_, FT)) =>
                (match FT with | .tind _ _ => true | _ => false) && (match w with | .abs _ => true | _ => false)
            | none => false
          | none => false
        | _ => false)]
  check st :=
    ((bindings st.env).filterMap fun (f, i, b) => match b.ty, b.val with
      | some (.tInd n _), .abs σ =>
        if indHead? (st.absTy.getD σ .bot) == some n then none
        else some ⟨"an unknown at a binding of an inductive type, with another type",
          s!"{b.hint.name} (binding {f}.{i}) : {n}(…) holds σ{σ} : {clip (st.absTy.getD σ .bot).pp}"⟩
      | _, _ => none) ++
    ((posVals st.env).flatMap fun (p, v) =>
      let bad := fun (w : Value) => match w with
        | .ind ty c _ _ fs => match st.inds.find? (·.name == ty) with
          | some d => match d.ctors[c]? with
            | some (_, flds) => (fs.zip flds).any fun (w, (_, FT)) => match FT, w with
              | .tind m _, .abs σ => indHead? (st.absTy.getD σ .bot) != some m
              | _, _ => false
            | none => false
          | none => false
        | _ => false
      if v.anyAtom bad then [⟨"an unknown field declared `E(…)`, with another type", s!"{posName st.env p}: {clip v.pp}"⟩] else [])

/-- What may sit at a place declared an inductive `n` of the declarations: `⊥`, `⋆`, an unknown, a
sealed program, a loan, a constructor value of `n`, or a mark over any of these (`Value.fitsInd`,
`Steps/Statements.lean`, mirrored EXACTLY; docs/31 D44: first a mark over anything). -/
def fitsInd (n : String) : Value → Bool
  | .bot | .proof | .abs _ | .sealed _ | .loan _ => true
  | .gloan _ w => fitsInd n w
  | .ind ty _ _ _ _ => ty == n
  | _ => false

/-- (V) A place declared an inductive holds a value of that inductive or a stand-in for one: at a
binding whose declared reading is `.ind n _` with `n` declared, and at a constructor field whose
declared type is written `E(…)` with `E` declared. -/
def valueFits : Clause where
  name := "(V, candidate) a place declared an inductive holds one of its values or a stand-in"
  premises := [
    ("a binding is declared an inductive of the declarations", fun st => (bindings st.env).any fun (_, _, b) =>
      match b.decl with | .ind n _ => (st.inds.find? (·.name == n)).isSome | _ => false)]
  check st :=
    ((bindings st.env).filterMap fun (f, i, b) => match b.decl with
      | .ind n _ =>
        if (st.inds.find? (·.name == n)).isSome && !fitsInd n b.val then
          some ⟨s!"a binding declared an inductive holds something else", s!"{b.hint.name} (binding {f}.{i}) : {n}(…) holds {clip b.val.pp}"⟩
        else none
      | _ => none) ++
    ((posVals st.env).flatMap fun (p, v) =>
      let bad := fun (w : Value) => match w with
        | .ind ty c _ _ fs => match st.inds.find? (·.name == ty) with
          | some d => match d.ctors[c]? with
            | some (_, flds) => (fs.zip flds).any fun (w, (_, FT)) => match FT with
              | .tind m _ => (st.inds.find? (·.name == m)).isSome && !fitsInd m w
              | _ => false
            | none => false
          | none => false
        | _ => false
      if v.anyAtom bad then [⟨"a field declared `E(…)` holds something else", s!"{posName st.env p}: {clip v.pp}"⟩] else [])

/-- (R) A binding declared a borrow type holds a borrow, `⊥`, a loan or a mark over one (so `*p` exists
where `p` holds anything else than `⊥`). -/
def refFits : Value → Bool
  | .borrow _ _ | .bot | .loan _ => true
  | .gloan _ w => refFits w
  | _ => false

def refHolds : Clause where
  name := "(R, candidate) a binding declared a borrow type holds a borrow, ⊥ or a loan"
  premises := [("a binding is declared a borrow type", fun st => (bindings st.env).any fun (_, _, b) =>
    match b.decl with | .ref _ => true | _ => false)]
  check st := (bindings st.env).filterMap fun (f, i, b) => match b.decl with
    | .ref _ => if refFits b.val then none
      else some ⟨"a binding declared a borrow type holds something else", s!"{b.hint.name} (binding {f}.{i}) holds {clip b.val.pp}"⟩
    | _ => none

/-- (A) A constructor value of a declared inductive has its constructor's number of fields. -/
def arity : Clause where
  name := "(A, candidate) a constructor value has its constructor's fields"
  check st := (posVals st.env).flatMap fun (p, v) =>
    let bad := fun (w : Value) => match w with
      | .ind ty c _ _ fs => match st.inds.find? (·.name == ty) with
        | some d => match d.ctors[c]? with
          | some (_, flds) => fs.length != flds.length
          | none => true
        | none => false
      | _ => false
    if v.anyAtom bad then [⟨"a constructor value with the wrong fields", s!"{posName st.env p}: {clip v.pp}"⟩] else []

/-- The labels of every loan and mark anywhere in a value, sealed programs and code included
(`Value.loans`). -/
def allLoans (v : Value) : List Nat := v.loans

/-- (L) Every loan and mark anywhere in Ω, inside sealed programs and code included, is of a live
borrow ([End] substitutes a loan everywhere its borrow ends, and removes its marks). With it, a
sealed program with no live hole holds no loan (`MovedPlace.sealed_loanFree`). -/
def loansLive : Clause where
  name := "(L, candidate) every loan and mark anywhere in Ω is of a live borrow"
  premises := [("a loan or mark inside a sealed program or code", fun st => (posVals st.env).any fun (_, v) =>
    v.anyAtom fun | .sealed t => !t.loans.isEmpty | .clo cs t _ => !t.loans.isEmpty || !(Value.loansList cs).isEmpty | _ => false)]
  check st := (posVals st.env).flatMap fun (p, v) => (allLoans v).eraseDups.filterMap fun l =>
    if liveLoan st.env l then none else some ⟨"a loan or mark of an ended borrow", s!"{posName st.env p}: label {l} in {clip v.pp}"⟩

/-- (L′) (lead73, RULING-73-L: the restatement of (L)): every LOAN anywhere in Ω, and every loan or MARK inside a sealed
program, is of a live borrow; a mark outside a sealed program is asked nothing here (static ends, rules 1 and 2:
`callFn`'s and `joinEnds`' marks are for a label RESERVED before the body or the arm runs, inert until
`lendEnv (.ended g ks)` hands them on: `MarkProbe.V1`). Mirrors `ShapeFacts.loans` exactly. -/
def loansLiveL' : Clause where
  name := "(L′) every loan anywhere (sealed programs and code included) is of a live borrow; a mark is asked only its bound (RULING-77-L, D393)"
  premises := [("a mark of a label whose borrow is not in Ω", fun st => (posVals st.env).any fun (_, v) =>
    v.anyAtom fun | .gloan g _ => !liveLoan st.env g | _ => false),
    ("... inside a sealed program", fun st => (posVals st.env).any fun (_, v) =>
    v.anyAtom fun | .sealed t => t.anyAtom (fun | .gloan g _ => !liveLoan st.env g | _ => false) | _ => false)]
  check st := (posVals st.env).flatMap fun (p, v) => (v.loans.eraseDups.filter fun l =>
      v.anyAtom (· == .loan l) && !liveLoan st.env l).map fun l =>
    ⟨"a loan of a borrow that is not live", s!"{posName st.env p}: label {l} in {clip v.pp}"⟩

/-- Planted, FALSE: "no live borrow has a fill". It reads the same sites and live labels as (ii) and
(iii), so its violations must be exactly the states (ii)'s first premise counts. -/
def plantedFill : Clause where
  name := "(planted) no live borrow has a fill"
  planted := true
  check st := (liveSites st.env).filterMap fun (l, x) =>
    if x.fill then some ⟨s!"a live fill ({siteForm st.env x}) at {posKind x.pos}", s!"borrow {l} at {posName st.env x.pos}, {ppPath x.path}"⟩ else none

/-- Planted, FALSE: "no type or record holds an unknown". It walks the same types and records as
(i), with the atom test changed. -/
def plantedAbs : Clause where
  name := "(planted) no type or record holds an unknown"
  planted := true
  check st := (typesAndRecords st).filterMap fun (c, w, v) =>
    if v.anyAtom (fun | .abs _ => true | _ => false) then some ⟨s!"{c} holds an unknown", s!"{c} {w}: {clip v.pp}"⟩ else none

/-! ### The shape facts at every place in scope (docs/31 D34, D40)

The candidates (U), (V), (R) above read only bindings' declared readings and constructor fields
whose declared type is written `E(…)`. The Lean form quantifies over every place in scope and its
declared reading as the decisions give it (`Decisions.placeDecl` at the top frame's readings). This
clause closes the gap: it walks every place of the top frame that exists (a binding, the fields of
a constructor value, the content of a borrow, through marks), asks the checker's own `placeDecl`
(live, at the state) for its reading, and checks (U), (V) and (R) there; at a place holding a sealed
program whose reading is an inductive, it also asks the checker's `placeType?` (P: `exit_sealed`'s
alignment of the computed type with the declared reading). -/

/-- The places of the top frame under `q` holding `v`, with their values, to a depth. -/
def placesIn (q : Place) : Value → Nat → List (Place × Value)
  | v, 0 => [(q, v)]
  | v, n + 1 => (q, v) :: match v with
    | .gloan _ w => (placesIn q w n).drop 1
    | .borrow _ w => placesIn (.deref q) w n
    | .ind t c _ _ fs => (fs.zipIdx).flatMap fun (w, i) => placesIn (.field ⟨t, c, i, ""⟩ q) w n
    | _ => []

def topPlaces (st : MState) : List (Place × Value) :=
  match st.env.back? with
  | some fr => (List.range fr.binds.size).flatMap fun o => placesIn (.var o) (fr.binds[fr.binds.size - 1 - o]!).val 8
  | none => []

/-- The checker's declared reading of a place, live at the state. -/
def declAt (st : MState) (q : Place) : Option DeclInfo :=
  match (runMachine (withLive true (Ochr.placeDecl 1000 [] q)) st 100000).1 with
  | .ok d _ => some d
  | _ => none

def shapeViols (st : MState) : List Viol :=
  (topPlaces st).flatMap fun (q, v) =>
    let pq := (posName st.env (match st.env.back? with | some fr => .bind (st.env.size - 1) (fr.binds.size - 1 - q.root) | none => .bind 0 0))
    match declAt st q with
    | some (.ind n _) =>
      if (st.inds.find? (·.name == n)).isNone then [] else
      (if fitsInd n v then [] else [⟨"(V) a place declared an inductive holds something else", s!"{pq}…: {n}(…) holds {clip v.pp}"⟩]) ++
      (match v with
        | .abs σ => if indHead? (st.absTy.getD σ .bot) == some n then []
          else [⟨"(U) an unknown at a place declared an inductive has another type", s!"{pq}…: {n}(…) holds σ{σ} : {clip (st.absTy.getD σ .bot).pp}"⟩]
        | .sealed _ => match (runMachine (Ochr.placeType? 1000 q) st 1000000).1 with
          | .ok (some T) _ => if indHead? T == some n then []
            else [⟨"(P) a sealed program's computed type is not its declared inductive", s!"{pq}…: {n}(…), placeType? gives {clip T.pp}"⟩]
          | _ => [⟨"(P) a sealed program's computed type is missing", s!"{pq}…: {n}(…)"⟩]
        | _ => [])
    | some (.ref _) =>
      if refFits v then [] else [⟨"(R) a place declared a borrow type holds something else", s!"{pq}…: holds {clip v.pp}"⟩]
    | _ => []

def shapeFacts : Clause where
  name := "(U, V, R, P) at every place in scope, by the checker's declared reading"
  premises := [
    ("a place in scope is declared an inductive", fun st => (topPlaces st).any fun (q, _) =>
      match declAt st q with | some (.ind n _) => (st.inds.find? (·.name == n)).isSome | _ => false),
    ("... and holds an unknown", fun st => (topPlaces st).any fun (q, v) =>
      (match v with | .abs _ => true | _ => false) && (match declAt st q with | some (.ind _ _) => true | _ => false)),
    ("... and holds a sealed program", fun st => (topPlaces st).any fun (q, v) =>
      (match v with | .sealed _ => true | _ => false) && (match declAt st q with | some (.ind _ _) => true | _ => false)),
    ("a place in scope below a binding is declared an inductive", fun st => (topPlaces st).any fun (q, _) =>
      !(q matches .var _) && (match declAt st q with | some (.ind _ _) => true | _ => false)),
    ("a place in scope is declared a borrow type", fun st => (topPlaces st).any fun (q, _) =>
      match declAt st q with | some (.ref _) => true | _ => false)]
  check st := shapeViols st

/-! ### (N): constructor values of data declarations (docs/31 D47) -/

/-- `Steps.dataCtorBad`, mirrored EXACTLY. -/
def dataCtorBad (Γ : List IndDecl) : Value → Bool
  | .ind n _ _ _ _ => match Γ.find? (·.name == n) with
    | some d => d.sort == 0 || d.name == "Nat"
    | none => true
  | _ => false

/-- (N) (`ShapeFacts.ctors`): every constructor value anywhere in Ω is of a data declaration of the
state's declarations, not named `Nat`. -/
def ctorsData : Clause where
  name := "(N) every constructor value is of a data declaration, not named Nat"
  premises := [("a constructor value in Ω", fun st => (posVals st.env).any fun (_, v) =>
    v.anyAtom fun | .ind .. => true | _ => false)]
  check st := (posVals st.env).filterMap fun (p, v) =>
    if v.anyAtom (dataCtorBad st.inds) then
      some ⟨s!"a constructor value of a Prop or undeclared or Nat declaration, at {posKind p}", s!"{posName st.env p} = {clip v.pp}"⟩
    else none


/-- The place steps into a field only through a one-constructor inductive, as the join's grain
(`jdGrain`) asks, by the checker's declared readings. -/
def atGrain (st : MState) : Place → Bool
  | .var _ => true
  | .deref p => atGrain st p
  | .proj _ p | .field _ p => atGrain st p && match declAt st p with
    | some (.ind n _) => match st.inds.find? (·.name == n) with
      | some d => d.ctors.length == 1
      | none => false
    | _ => false

/-- A declared reading that is a data inductive of the declarations. -/
def isDataInd (st : MState) : Option DeclInfo → Bool
  | some (.ind n _) => match st.inds.find? (·.name == n) with
    | some d => d.sort != 0
    | none => false
  | _ => false

/-- (C⋆) (`ShapeFacts.proofCopy`, docs/31 D49, restated by the slice 2026-11-20): a place in scope
AT THE JOIN'S GRAIN holding `⋆`, at a variable as below one, is declared a copy type, by the
checker's own `placeDecl` and `declCopy`; so the join, which moves no copy, never drops a `⋆`, and
the reference's drop needs no test of the meaning at the place. Before main's D100 false at a
variable declared a Π into proofs or a borrow of a proposition (6,447 states); first stated for
every place below a variable, false at a data field of a proof (read `other`, off the grain), which
this walk, stepping into no `⋆`, never visits. The grain test is the checker's declared readings
(`atGrain`). -/
def proofCopy : Clause where
  name := "(C⋆) a place at the grain holding ⋆ is declared a copy type"
  premises := [
    ("a place in scope holds ⋆", fun st => (topPlaces st).any fun (_, v) => v matches .proof),
    ("... at the grain", fun st => (topPlaces st).any fun (q, v) => (v matches .proof) && atGrain st q),
    ("... at the grain, below a binding", fun st => (topPlaces st).any fun (q, v) =>
      (v matches .proof) && !(q matches .var _) && atGrain st q),
    ("... declared a data inductive (a field step could pass through it)", fun st => (topPlaces st).any fun (q, v) =>
      (v matches .proof) && isDataInd st (declAt st q))]
  check st := (topPlaces st).filterMap fun (q, v) =>
    if !(v matches .proof) || !atGrain st q then none else
    match declAt st q with
    | some d => match (runMachine (Ochr.declCopy 1000 d) st 100000).1 with
      | .ok true _ => none
      | _ => some ⟨"a place holding ⋆ is declared a type that is not a copy", s!"{q.root}…: {d.beq .prop}"⟩
    | none => some ⟨"a place holding ⋆ has no declared reading", s!"{q.root}"⟩

/-- The content of the borrow `l`, where some position holds it. -/
def holderContent (st : MState) (l : Nat) : Option Value :=
  (posVals st.env).findSome? fun (_, v) => match v with
    | .borrow m w => if m == l then some w else none
    | _ => none

def sortIsProp (st : MState) (T : Value) : Bool :=
  match (runMachine (Ochr.sortOf 1000 T) st 100000).1 with
  | .ok 0 _ => true
  | _ => false

/-- Why a value at the place `q` could mean `⋆` (the atoms whose meaning is not their own: an
unknown of a proposition, a sealed program of one, a loan whose borrow holds `⋆` or such an
unknown, through a mark), or `none`. -/
def meansProof (st : MState) (q : Place) : Value → Option String
  | .gloan _ w => meansProof st q w
  | .abs σ => if sortIsProp st (st.absTy.getD σ .bot) then some s!"σ{σ} of a proposition" else none
  | .sealed _ => match (runMachine (Ochr.placeType? 1000 q) st 1000000).1 with
    | .ok (some T) _ => if sortIsProp st T then some "a sealed program of a proposition" else none
    | _ => none
  | .loan l => match holderContent st l with
    | some .proof => some s!"a loan ℓ{l} whose borrow holds ⋆"
    | some (.abs σ) => if sortIsProp st (st.absTy.getD σ .bot) then some s!"a loan ℓ{l} whose borrow holds σ{σ} of a proposition" else none
    | _ => none
  | _ => none

/-- (D⋆) (`dataMean_ne_proof`, `access_root_not_proof`, docs/31 D54): a place in scope of a
non-copy reading that holds data (not `⋆`, `⊥` or a borrow) holds nothing the reference reads as
`⋆`, and nothing the checker's access turns into `⋆` (a loan whose borrow holds `⋆`). The atoms
checked are those whose meaning is not fixed by their form. A clause since the slice:
`ShapeFacts.dataNotProof` (`Steps/Statements.lean`), with `MeansProof` mirroring `meansProof`; the
Lean form asks it at every place in scope (this walk stops at depth 8 and steps into fields by
constructor field), and runs `sortOf`/`placeType?` at any fuel from any state the same up to the move
log and the refinements (`SameDec`), where this runs them at the state itself with fixed fuel. -/
def dataNotProof : Clause where
  name := "(D⋆, retired: replaced by (D⋆T); a report) a place of a non-copy reading holding data holds nothing meaning ⋆"
  report := true
  premises := [
    ("a place in scope holds an unknown", fun st => (topPlaces st).any fun (_, v) => v matches .abs _),
    ("a place in scope holds a sealed program", fun st => (topPlaces st).any fun (_, v) => v matches .sealed _),
    ("a place in scope holds a loan", fun st => (topPlaces st).any fun (_, v) => v matches .loan _),
    ("a place in scope holds a loan whose borrow holds ⋆", fun st => (topPlaces st).any fun (_, v) =>
      match v with | .loan l => holderContent st l == some .proof | _ => false)]
  check st := (topPlaces st).filterMap fun (q, v) =>
    if v matches .proof || v matches .bot || v matches .borrow .. then none else
    match meansProof st q v with
    | none => none
    | some m => match declAt st q with
      | some d => match (runMachine (Ochr.declCopy 1000 d) st 100000).1 with
        | .ok true _ => none
        | _ => some ⟨"a place of a non-copy reading holds data meaning ⋆", s!"{q.root}…: {m}"⟩
      | none => some ⟨"a place holding data meaning ⋆ has no declared reading", s!"{q.root}…: {m}"⟩

def isCtorV : Value → Bool
  | .ind .. => true
  | _ => false

/-- A value under its marks. -/
def underMarks : Value → Value
  | .gloan _ w => underMarks w
  | v => v

/-- (Vℓ, CANDIDATE, the slice): a loan at a place declared an inductive `n` of the declarations
(under marks) is of a borrow whose content fits `n` (`fitsInd`). What (V) needs to survive the
borrow's [End], which puts that content at the place; not a clause (its preservation belongs to
the access step). A loan whose borrow is not in Ω (inert) is not checked. -/
def loanContentFits : Clause where
  name := "(Vℓ, candidate) a loan at a place declared an inductive is of a borrow whose content fits it"
  premises := [
    ("a place declared an inductive holds a loan", fun st => (topPlaces st).any fun (q, v) =>
      (underMarks v matches .loan _) &&
        (match declAt st q with | some (.ind n _) => (st.inds.find? (·.name == n)).isSome | _ => false)),
    ("... whose borrow holds a constructor value", fun st => (topPlaces st).any fun (q, v) =>
      (match underMarks v with
        | .loan l => (match holderContent st l with | some c => isCtorV (underMarks c) | none => false)
        | _ => false) &&
        (match declAt st q with | some (.ind n _) => (st.inds.find? (·.name == n)).isSome | _ => false))]
  check st := (topPlaces st).filterMap fun (q, v) =>
    match underMarks v, declAt st q with
    | .loan l, some (.ind n _) =>
      if (st.inds.find? (·.name == n)).isNone then none else
      match holderContent st l with
      | some c => if fitsInd n c then none
        else some ⟨"a loan at a place declared an inductive is of a borrow whose content does not fit it",
          s!"{q.root}…: {n}(…) holds loan {l}, whose borrow holds {clip c.pp}"⟩
      | none => none
    | _, _ => none

/-- A declared reading, briefly. -/
partial def declStr : DeclInfo → String
  | .sort l => s!"sort {l}"
  | .prop => "prop"
  | .pi c => s!"pi({declStr c})"
  | .ref a => s!"ref({declStr a})"
  | .unit => "unit"
  | .ind n _ => s!"ind {n}"
  | .alt ds => s!"alt[{", ".intercalate (ds.map declStr)}]"
  | .other => "other"
  | .any => "any"
  | .conflict => "conflict"

/-- The places in scope whose declared reading is not a copy (`declCopy` does not run to `true`),
with their values and readings. -/
def nonCopyPlaces (st : MState) : List (Place × Value × DeclInfo) :=
  (topPlaces st).filterMap fun (q, v) => match declAt st q with
    | some d => match (runMachine (Ochr.declCopy 1000 d) st 100000).1 with
      | .ok true _ => none
      | _ => some (q, v, d)
    | none => none

/-- The checker's computed type of a place (`Machine.placeType?`), at the state. -/
def placeTypeOf (st : MState) (q : Place) : Option Value :=
  match (runMachine (Ochr.placeType? 1000 q) st 1000000).1 with
  | .ok (some T) _ => some T
  | _ => none

/-- The head of a value, briefly. -/
def valHead : Value → String
  | .gfn _ => "a global function name" | .clo .. => "a closure" | .abs _ => "an unknown"
  | .sealed _ => "a sealed program" | .loan _ => "a loan" | .gloan _ _ => "a mark"
  | .borrow _ _ => "a borrow" | .ind .. => "a constructor value" | .zero | .succ _ => "a number"
  | .unit => "()" | .proof => "⋆" | .bot => "⊥" | _ => "a type"

/-- The place is the top frame's first binding (a function's own binding, `self`). -/
def isSelf (st : MState) (q : Place) : Bool :=
  match q, st.env.back? with
  | .var o, some fr => o + 1 == fr.binds.size
  | _, _ => false

/-- (D⋆T) (`ShapeFacts.typeNotProp`, the slice): a place in scope whose declared reading is not a
copy and which holds neither `⋆` nor `⊥` has a computed type (`placeType?`) that the checker's sort
test (`sortOf … = 0`) does not call a proposition. Replaced the per-value (D⋆). Refuted on the suite
before main's D100 (a place declared a Π into proofs was no copy, and a function's or closure's own
binding of a proof-valued type holds the function's name or the closure, not `⋆`: 19,132 states);
holds since D100 (every proposition is a copy). -/
def typeNotProp : Clause where
  name := "(D⋆T, a report since the slice's dropAt) a non-copy place holding neither ⋆ nor ⊥ has a computed type that is no proposition"
  report := true
  premises := [
    ("a non-copy place in scope holds neither ⋆ nor ⊥", fun st => (nonCopyPlaces st).any fun (_, v, _) =>
      !(v matches .proof) && !(v matches .bot)),
    ("... and has a computed type", fun st => (nonCopyPlaces st).any fun (q, v, _) =>
      !(v matches .proof) && !(v matches .bot) && (placeTypeOf st q).isSome),
    ("... and has none (placeType? fails or gives none)", fun st => (nonCopyPlaces st).any fun (q, v, _) =>
      !(v matches .proof) && !(v matches .bot) && (placeTypeOf st q).isNone)]
  check st := (nonCopyPlaces st).filterMap fun (q, v, d) =>
    if v matches .proof || v matches .bot then none else
    match placeTypeOf st q with
    | some T => if sortIsProp st T then
        some ⟨s!"a non-copy place ({declStr d}) holding {if q matches .var _ then "at a variable" else "below a variable"} data of a proposition: {valHead v}{if isSelf st q then ", the function's own binding" else ""}",
          s!"{q.root}…: holds {clip v.pp} : {clip T.pp}"⟩ else none
    | none => none

/-- The checker's notion of an OPEN value (D64 [Repack], as `repackCheck` applies it at a
whole-again point): a value that does not fit its type `T` by the telescopes of the dependent
constructors inside it (`packedErr`), its lent parts read as unknowns of their types
(`lentUnknown`). Run at the state, its effects discarded. -/
def isOpenAt (st : MState) (v T : Value) : Bool :=
  match (runMachine (do let v' ← Ochr.lentUnknown 1000 v; Ochr.packedErr 1000 v' T) st 1000000).1 with
  | .ok (some _) _ => true
  | _ => false

/-- A `⊥` in a value outside sealed programs and code (a partly moved value). -/
def hasBotShallow : Value → Bool
  | .bot => true
  | .ind _ _ _ _ fs => fs.attach.any fun ⟨w, _⟩ => hasBotShallow w
  | .gloan _ w | .borrow _ w | .succ w => hasBotShallow w
  | _ => false

/-- `packedErr`, with a moved-out part (`⊥`) taken to fit: a partly moved value is open exactly
when its other parts do not fit their types from the earlier fields (a rewritten index invalidates
the proof fields that mention it, `⊥`, so an open value is often partly moved too, docs/31: the
slice's probe `O1`). A field type that cannot be computed (it reads a moved part) is not counted.
Dev tooling: `partial`. -/
partial def packedErrSkipBot (fuel : Nat) (v T : Value) : M (Option String) := do
  match v with
  | .bot => pure none
  | .gloan _ w => packedErrSkipBot fuel w T
  | .ind t c _ _ fs =>
    if !hasBotShallow v then return ← Ochr.packedErr fuel v T
    let d ← Ochr.lookupInd t
    let some as := (match T with
        | .tInd n as => if n == t then some as else none
        | _ => none)
      | return some s!"{v} is not of type {T}"
    let tel ← Ochr.fieldTypesOf fuel d as c fs
    for ((_, Tf), fv) in tel.zip fs do
      if let some m ← packedErrSkipBot fuel fv Tf then return some m
    pure none
  | _ => Ochr.packedErr fuel v T

/-- Open at `T`, a moved-out part taken to fit (`packedErrSkipBot`), lent parts read as unknowns. -/
def isOpenAtSkipBot (st : MState) (v T : Value) : Bool :=
  match (runMachine (do let v' ← Ochr.lentUnknown 1000 v; packedErrSkipBot 1000 v' T) st 1000000).1 with
  | .ok (some _) _ => true
  | _ => false

/-- The places in scope holding a constructor value (under marks) that is open at its computed
type, a moved-out part taken to fit. (First written excluding every partly moved value, which hid
the open values whose proof field the rewrite of an index had invalidated: corrected.) -/
def openPlaces (st : MState) : List (Place × Value) :=
  (topPlaces st).filterMap fun (q, v) => match underMarks v with
    | .ind .. => match placeTypeOf st q with
      | some T => if isOpenAtSkipBot st (underMarks v) T then some (q, underMarks v) else none
      | none => none
    | _ => none

/-- The places in scope holding a partly moved constructor value (a `⊥` inside) that `packedErr`
reports, which this walk does not tell from an open one. -/
def partlyMovedReported (st : MState) : List (Place × Value) :=
  (topPlaces st).filterMap fun (q, v) => match underMarks v with
    | .ind .. => if !hasBotShallow (underMarks v) then none else match placeTypeOf st q with
      | some T => if isOpenAt st (underMarks v) T then some (q, underMarks v) else none
      | none => none
    | _ => none

/-- REPORT (the slice's measurement): the fields of open values, by what they hold. An unknown is
typed by the assignment wherever it sits; anything else in a field of an open value has no
membership in the model (`OpenIn`). -/
def openFields : Clause where
  name := "(report) what the fields of an open value hold"
  report := true
  premises := [
    ("a place in scope holds an open value", fun st => !(openPlaces st).isEmpty),
    ("... with a field other than an unknown, ⊥ or ⋆", fun st => (openPlaces st).any fun (_, v) => match v with
      | .ind _ _ _ _ fs => fs.any fun f => !(f matches .abs _) && !(f matches .bot) && !(f matches .proof)
      | _ => false),
    ("... with a sealed program in a field", fun st => (openPlaces st).any fun (_, v) => match v with
      | .ind _ _ _ _ fs => fs.any fun f => (f matches .sealed _)
      | _ => false),
    ("... partly moved too", fun st => (openPlaces st).any fun (_, v) => hasBotShallow v)]
  check st := (openPlaces st).flatMap fun (q, v) => match v with
    | .ind t _ _ _ fs => (fs.filter fun f => !(f matches .abs _)).map fun f =>
        ⟨s!"an open value {if q matches .var _ then "at a variable" else "below a variable"}: a field holds {valHead f}",
          s!"{q.root}…: {clip v.pp} : {t}"⟩
    | _ => []

/-- A place's strict prefixes. -/
def prefixesOf : Place → List Place
  | .var _ => []
  | .deref p | .proj _ p | .field _ p => p :: prefixesOf p

/-- REPORT (the slice's measurement): a place the join could drop (in scope, at the grain, of a
non-copy reading, holding neither ⋆ nor ⊥) with an open value at a strict prefix. -/
def droppedUnderOpen : Clause where
  name := "(report) a place the join could drop with an open value above it"
  report := true
  premises := [
    ("a place at the grain below a variable, non-copy, holding data", fun st => (nonCopyPlaces st).any fun (q, v, _) =>
      !(q matches .var _) && !(v matches .proof) && !(v matches .bot) && atGrain st q),
    ("a place in scope holds an open value", fun st => !(openPlaces st).isEmpty)]
  check st :=
    let opens := openPlaces st
    (nonCopyPlaces st).filterMap fun (q, v, d) =>
      if (q matches .var _) || v matches .proof || v matches .bot || !atGrain st q then none else
      match (prefixesOf q).find? (fun p => opens.any fun (o, _) => placeEq o p) with
      | some p => some ⟨s!"a non-copy place at the grain ({declStr d}) holding {valHead v} under an open value",
          s!"{q.root}…: holds {clip v.pp}; open at depth {(prefixesOf p).length}"⟩
      | none => none

/-- REPORT (not a clause): the non-copy places in scope that hold `⋆`, by where and by declared
reading. -/
def nonCopyProof : Clause where
  name := "(report) a non-copy place holding ⋆"
  report := true
  premises := [("a non-copy place holds ⋆", fun st => (nonCopyPlaces st).any fun (_, v, _) => v matches .proof)]
  check st := (nonCopyPlaces st).filterMap fun (q, v, d) =>
    if v matches .proof then
      some ⟨s!"⋆ {if q matches .var _ then "at a variable" else "below a variable"} declared {declStr d}",
        s!"{q.root}…: {declStr d}"⟩
    else none

/-- REPORT (not a clause): the top frame's bindings with no stored type (`ty` and `lazyTy` both
`none`), where `Good`'s membership says nothing of the binding. -/
def untypedBindings : Clause where
  name := "(report) a binding of the top frame with no stored type"
  report := true
  premises := [
    ("a binding of the top frame has no stored type", fun st => match st.env.back? with
      | some fr => fr.binds.any fun b => b.ty.isNone && b.lazyTy.isNone
      | none => false),
    ("... outside a private copy", fun st => st.privateDepth == 0 && match st.env.back? with
      | some fr => fr.binds.any fun b => b.ty.isNone && b.lazyTy.isNone
      | none => false),
    ("... at a non-copy place holding neither ⋆ nor ⊥", fun st => (nonCopyPlaces st).any fun (q, v, _) =>
      (q matches .var _) && !(v matches .proof) && !(v matches .bot) &&
      (match st.env.back? with
        | some fr => match fr.binds[fr.binds.size - 1 - q.root]? with
          | some b => b.ty.isNone && b.lazyTy.isNone
          | none => false
        | none => false))]
  check st := match st.env.back? with
    | some fr => (List.range fr.binds.size).filterMap fun o =>
      let b := fr.binds[fr.binds.size - 1 - o]!
      if b.ty.isNone && b.lazyTy.isNone then
        some ⟨s!"an untyped binding {if st.privateDepth > 0 then "inside a private copy" else "outside private copies"}, declared {declStr b.decl}{if b.val matches .proof then ", holding ⋆" else if b.val matches .bot then ", holding ⊥" else ""}",
          s!"{b.hint.name}: {clip b.val.pp}"⟩
      else none
    | none => []

/-- (Hη) (`ShapeFacts.etaHint`, docs/31 D55): every η record is top-hint-free (a constructor value
of fresh unknowns that records its parameters, `ctorRefinement`), so it means its unknown at every
hint (`etaRecorded_sim`). -/
def etaHintFree : Clause where
  name := "(Hη) every η record is top-hint-free"
  premises := [("an η record", fun st => !st.etaRefs.isEmpty),
    ("an η record of a declaration with parameters", fun st => st.etaRefs.any fun (_, r) => match r with
      | .ind n _ _ _ _ => match st.inds.find? (·.name == n) with | some d => !d.params.isEmpty | none => false
      | _ => false)]
  check st := st.etaRefs.filterMap fun (σ, r) =>
    if topHintFree st.inds r then none else some ⟨"an η record reads the hint", s!"σ{σ} := {clip r.pp}"⟩

/-- (Hη≠) (`ShapeFacts.etaNoSelf`, the slice, main's decision 2026-11-20): no η record names its own
unknown (`ctorRefinement` makes its fields fresh; the parameters it records are the unknown's
type's). What `refine_step`'s `RefineOk` asks of a recorded refinement. -/
def etaNoSelf : Clause where
  name := "(Hη≠) an η record does not name its unknown"
  premises := [("an η record", fun st => !st.etaRefs.isEmpty)]
  check st := st.etaRefs.filterMap fun (σ, r) =>
    if r.hasAbs σ then some ⟨"an η record names its unknown", s!"σ{σ} := {clip r.pp}"⟩ else none

/-- REPORT (the stronger form main asked for first, false): where an η record names an unknown made
before its own, in its recorded parameters or in its fields. -/
def etaOlder : Clause where
  name := "(report) an η record naming an older unknown"
  report := true
  premises := [("an η record", fun st => !st.etaRefs.isEmpty)]
  check st := st.etaRefs.filterMap fun (σ, r) =>
    let old (v : Value) : Bool := v.anyAtom (fun | .abs τ => decide (τ < σ) | _ => false)
    if old r then
      let (inPs, inFs) := match r with
        | .ind _ _ _ ps fs => (ps.any old, fs.any old)
        | _ => (false, true)
      some ⟨s!"an η record names an older unknown (in its parameters: {inPs}, in its fields: {inFs})",
        s!"σ{σ} := {clip r.pp}; params {match r with | .ind _ _ _ ps _ => ", ".intercalate (ps.map fun (p : Value) => p.pp) | _ => "-"}"⟩
    else none

/-- A type evidently empty: a declared inductive with no constructor, or an equation between two
closed values with different heads (`0` and `S(_)`, two constructors of one declaration). -/
def evidentlyEmpty (st : MState) : Value → Bool
  | .tInd n _ => match st.inds.find? (·.name == n) with
    | some d => d.ctors.isEmpty
    | none => false
  | .tEq _ a b => match a, b with
    | .zero, .succ _ | .succ _, .zero => true
    | .ind t c _ _ _, .ind t' c' _ _ _ => t == t' && c != c'
    | _, _ => false
  | _ => false

/-- REPORT (main's warning, 2026-11-20, for `placeType?`'s step stated as a private computation):
an η record or a generalisation record naming an unknown whose type is evidently empty, so that no
typed assignment exists (the other lane found one left by a comparison's private copy). -/
def recordNamesEmpty : Clause where
  name := "(report) a record names an unknown of an evidently empty type"
  report := true
  premises := [("an η or generalisation record", fun st => !st.etaRefs.isEmpty || !st.neutrals.isEmpty)]
  check st :=
    let emptyAbs (v : Value) : List Nat := (List.range st.absTy.size).filter fun τ =>
      v.hasAbs τ && evidentlyEmpty st st.absTy[τ]!
    (st.etaRefs.filterMap fun (σ, r) => match emptyAbs r with
      | [] => none
      | τs => some ⟨s!"an η record names an unknown of an empty type{if st.privateDepth > 0 then " (inside a private copy)" else ""}",
          s!"σ{σ} := {clip r.pp}; empty: {τs}"⟩) ++
    (st.neutrals.filterMap fun (n, σ) => match emptyAbs n with
      | [] => none
      | τs => some ⟨"a generalisation record names an unknown of an empty type", s!"{clip n.pp} := σ{σ}; empty: {τs}"⟩)

/-- (Rd) (`ShapeFacts.readingsSorted`, docs/31 D77, D78): an unknown whose frozen reading is
`Sort l` (D96) has the type `Sort l`; with `Good` and `CtxOk` it makes the checker's `sortOf` sound
for the model (`sortOf_sound_stmt`). -/
def readingsSorted : Clause where
  name := "(Rd) an unknown read as Sort l has the type Sort l"
  premises := [("an unknown read as a sort", fun st => st.absDecl.any fun | DeclInfo.sort _ => true | _ => false)]
  check st := (List.range st.absTy.size).filterMap fun (σ : Nat) =>
    match (st.absDecl[σ]? : Option DeclInfo) with
    | some (DeclInfo.sort l) => match (st.absTy[σ]? : Option Value) with
      | some (Value.sort l') => if l' == l then none else
          some ⟨"an unknown read as a sort has another sort", s!"σ{σ} : Sort {l'}, read Sort {l}"⟩
      | some T => some ⟨"an unknown read as a sort has another type", s!"σ{σ} : {clip T.pp}, read Sort {l}"⟩
      | none => some ⟨"an unknown read as a sort has no type", s!"σ{σ}"⟩
    | _ => none

/-- (P⋆) (`ShapeFacts.proofBinds`, lead80, docs/31 D409; the clause (e1)): every binding read as a proof holds `⋆` or
`⊥`. Since main's D162 with no exception (a recursive lemma's own-name slot holds `⋆`). -/
def proofBindsC : Clause where
  name := "(P⋆) a binding read as a proof holds ⋆ or ⊥"
  premises := [("a binding read as a proof", fun st => st.env.any fun fr => fr.binds.any (·.decl.isProof))]
  check st := st.env.toList.flatMap fun fr => fr.binds.toList.filterMap fun b =>
    if b.decl.isProof && !(b.val matches .proof) && !(b.val matches .bot) then
      some ⟨"a binding read as a proof holds neither ⋆ nor ⊥", s!"{b.hint.name} = {clip b.val.pp}"⟩
    else none

/-! ### D104: every value the machine holds has a stored type

Not clauses of the spine's `Good` as it stands (D81 on `spine-lead` proposes the typed temporaries
it would read): the syntactic shadow of the membership `Good` would ask at a temporary. -/

/-- Every temporary, with its position and its stored type (`Frame.tempTys`). -/
def tempsOf (env : Env) : List (Pos × Value × Option Value) :=
  (List.range env.size).flatMap fun f =>
    let fr := env[f]!
    (List.range fr.temps.size).map fun i => (Pos.temp f i, fr.temps[i]!, fr.tempTys[i]?.join)

/-- In a typed run (`MState.typing`: the term being evaluated around this point is part of the
checked program), every temporary but a proof token `⋆` has a stored type (D104: a `⋆` whose
proposition was computed on a private copy over that copy's unknowns is held with none); in every
state, each frame has one stored type per temporary. Not checked inside a private copy: typing
belongs to an evaluation, not to a state, and a typed evaluation on a copy (a parameter's type, a
side of `Id`) shares frames with the untyped run below it, whose temporaries rightly have none
(`--deep-private` found 195,314 such states). D104's rule is a fact about pushes, tested at each
push, at every depth and in every copy, by `--pushes`. -/
def tempTyped : Clause where
  name := "(D104) in a typed run every temporary but ⋆ has a stored type"
  premises := [
    ("a typed run holds a temporary", fun st => st.typing && !(tempsOf st.env).isEmpty),
    ("an untyped run holds a temporary (not checked)", fun st => !st.typing && !(tempsOf st.env).isEmpty),
    ("(not checked) inside a private copy: typing belongs to an evaluation, not to a state, and a typed evaluation on a copy shares frames with the untyped run below it; D104's rule is tested at each push by `--pushes`", fun st =>
      st.privateDepth > 0 && st.typing && !(tempsOf st.env).isEmpty)]
  check st :=
    ((List.range st.env.size).filterMap fun f =>
      let fr := st.env[f]!
      if fr.temps.size == fr.tempTys.size then none else
        some ⟨"a frame's temporaries and their stored types out of step", s!"frame {f}: {fr.temps.size} temporaries, {fr.tempTys.size} types"⟩) ++
    (if !st.typing || st.privateDepth > 0 then [] else (tempsOf st.env).filterMap fun (p, v, T) =>
      if T.isSome || v == .proof then none else some ⟨"a temporary with no stored type, in a typed run", s!"{posName st.env p} = {clip v.pp}"⟩)

/-- A type former (not an unknown, a sealed program or another neutral). -/
def typeFormer : Value → Bool
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => true
  | _ => false

/-- The shape a value's stored type must have, where the value's head says it: a borrow at a borrow
type, and a value at a borrow type a borrow (or `⊥`, its borrow ended by a later access); a
constructor value at its own declaration's inductive type; a number at `Nat`. A neutral type (an
unknown, a stuck program) is not checked. A borrow with no stored type is a violation only in a typed
run: an untyped run holds one with none where it computed none (D104). -/
def shapeViol (typing : Bool) (v : Value) (T : Option Value) : Option String :=
  match v, T with
  | .borrow .., none => if typing then some "a borrow with no stored type, in a typed run" else none
  | .borrow .., some (.tRef _) => none
  | .borrow .., some _ => some "a borrow at a type that is not a borrow type"
  | .bot, _ => none
  | _, some (.tRef _) => some "a value that is not a borrow at a borrow type"
  | .ind ty .., some (.tInd ty' _) => if ty == ty' then none else some "a constructor value at another inductive type"
  | .ind .., some T => if typeFormer T then some "a constructor value at a type former that is not inductive" else none
  | .zero, some T | .succ _, some T =>
    if T == .tNat then none else if typeFormer T then some "a number at a type former other than Nat" else none
  | _, _ => none

def tempShape : Clause where
  name := "(D104) a temporary's stored type has its value's shape (a borrow at &C, a constructor value at its inductive, a number at Nat)"
  premises := [
    ("a temporary holds a borrow", fun st => (tempsOf st.env).any fun (_, v, _) => v.isBorrow),
    ("... in an untyped run", fun st => !st.typing && (tempsOf st.env).any fun (_, v, _) => v.isBorrow),
    ("a temporary holds a constructor value", fun st => (tempsOf st.env).any fun (_, v, _) => v matches .ind ..),
    ("a temporary holds a number", fun st => (tempsOf st.env).any fun (_, v, _) => v matches .zero | .succ _),
    ("a temporary's stored type is neutral (its shape not checked)", fun st =>
      (tempsOf st.env).any fun (_, _, T) => match T with | some T => !typeFormer T | none => false)]
  check st := (tempsOf st.env).filterMap fun (p, v, T) =>
    (shapeViol st.typing v T).map fun k => ⟨k, s!"{posName st.env p} : {match T with | some T => clip T.pp 120 | none => "(no type)"} = {clip v.pp}"⟩

/-- (WF11) for temporaries: no temporary's stored type holds a loan or a lent mark. -/
def tempNoLoan : Clause where
  name := "(D104) no temporary's stored type holds a loan or a lent mark"
  premises := [("a temporary's stored type mentions a run-time value", fun st =>
    (tempsOf st.env).any fun (_, _, T) => match T with | some T => T.anyAtom isValueAtom | none => false)]
  check st := (tempsOf st.env).filterMap fun (p, _, T) => match T with
    | some T => if T.anyAtom isLoanAtom then some ⟨s!"a temporary's stored type holds {loanForm T}", s!"{posName st.env p}: {clip T.pp}"⟩ else none
    | none => none

/-- D106: no step ends a borrow a value in flight holds, so a temporary at a borrow type still holds
its borrow, which is live (it is in Ω): it has not become `⊥` ([End] leaves `⊥` at the holder of a
borrow it ends). Stated on typed temporaries (D104: a temporary holding a borrow has a borrow type),
and on states outside private copies: a statement's run on its copy reads the current content,
which ends a borrow on the copy only, and the copy is discarded (`SubM(&*x, 0, LeZero(*x))`, whose
proof argument reads `*x` while the first argument borrows it, is ordinary accepted code); those
states are counted by a premise. -/
def tempLive : Clause where
  name := "(D106) outside a private copy, no temporary at a borrow type has lost its borrow"
  premises := [
    ("a temporary has a borrow type", fun st => (tempsOf st.env).any fun (_, _, T) => T matches some (.tRef _)),
    ("(not checked) inside a private copy, a temporary at a borrow type holds ⊥", fun st =>
      st.privateDepth > 0 && (tempsOf st.env).any fun (_, v, T) => (T matches some (.tRef _)) && v == .bot)]
  check st := if st.privateDepth > 0 then [] else (tempsOf st.env).filterMap fun (p, v, T) => match T, v with
    | some (.tRef _), .borrow .. => none
    | some (.tRef _), .bot => some ⟨"a temporary at a borrow type holds ⊥ (its borrow ended)", posName st.env p⟩
    | some (.tRef _), _ => some ⟨"a temporary at a borrow type holds a value that is not a borrow", s!"{posName st.env p} = {clip v.pp}"⟩
    | _, _ => none

/-- A function type written as one: a Π-type value whose code is a `pi` term (what `callFn`'s `let` takes as a deferred
call's record, and what `callType`/`declCallType` accept). -/
def piWritten : Value → Bool
  | .tPi _ (.pi ..) _ => true
  | _ => false

/-- A function value: a global function or a closure. -/
def isFnVal : Value → Bool
  | .gfn _ | .clo .. => true
  | _ => false

/-- The deferred type of the binding at `.bind f i`, evaluated as a read evaluates it (`Machine.bindTy?`). -/
def lazyEval (st : MState) (f i : Nat) : Option Value :=
  -- the one-shot readings a recorded state may carry from the term it was recorded at are cleared, as a read's own
  -- `evalAt` clears them for its sub-runs
  match (runMachine (Ochr.bindTy? 1000 (.bind f i))
      { st with tailDecl := none, headEval := false, tailNext := false } 200000).1 with
  | .ok T _ => T
  | _ => none

/-- The component `j` of a Π-type written as one (parameter `j`, or the codomain at `j = |ds|`, as `bindTy?` reads a
deferred type) is the term `&A` (machine12, the lead's ruling R2: swept and broken by a stuck block's codomain, an
embedded `&A`, docs/31 D192; kept as a report). -/
def lazyRefWritten : Value → Nat → Bool
  | .tPi _ (.pi _ ds c) _, j => if j < ds.length then (ds[j]? matches some (.ref _)) else (c matches .ref _)
  | _, _ => false

/-- R2's variant for the lead's re-ruling: the component is the term `&A` or the embedded type value `&A`. -/
def lazyRefWritten2 : Value → Nat → Bool
  | .tPi _ (.pi _ ds c) _, j =>
    let ok : Term → Bool := fun | .ref _ => true | .val (.tRef _) => true | _ => false
    if j < ds.length then (ds[j]?.map ok).getD false else ok c
  | _, _ => false

/-- (K) the invariant clause `Form.KindTyped` (lead28, docs/31 D188; restated by machine12 on the lead's rulings R1 and
R2, docs/31 D192, D194), mirrored EXACTLY: a binding holding a borrow whose type is stored stores `&A`; one whose type is
deferred, `(P, ws, j)`, has `P` a Π written as one whose component `j` is a borrow type as written (the term `&A` or an
embedded borrow type value, `lazyRefWritten2`, `Form`'s `Value.refAt`). A binding with neither is asked nothing; function
values are asked nothing (R1). Reported, NOT the clause: the first wording of R2 (the term `&A` only), which a stuck
block's codomain breaks (42 states of `CloseOffModel`, D192), and a deferred type that does not evaluate to `&A`. -/
def kindTyped : Clause where
  name := "(K) a binding holding a borrow stores &A, or defers a component that is a borrow type as written"
  premises := [
    ("a binding holds a borrow", fun st => (bindings st.env).any fun (_, _, b) => b.val.isBorrow),
    ("... in an untyped run", fun st => !st.typing && (bindings st.env).any fun (_, _, b) => b.val.isBorrow),
    ("... at a binding with no stored and no deferred type (asked nothing)", fun st => (bindings st.env).any fun (_, _, b) =>
      b.val.isBorrow && b.ty.isNone && b.lazyTy.isNone),
    ("... at a deferred type", fun st => (bindings st.env).any fun (_, _, b) => b.val.isBorrow && b.ty.isNone && b.lazyTy.isSome)]
  check st :=
    (bindings st.env).flatMap fun (f, i, b) =>
      if b.val.isBorrow then match b.ty with
        | some (.tRef _) => []
        | some T => [⟨"a borrow at a stored type that is not a borrow type", s!"{posName st.env (.bind f i)} : {clip T.pp 120} = {clip b.val.pp}"⟩]
        | none => match b.lazyTy with
          | none => []
          | some (P, _, j) =>
            let where_ := s!"{posName st.env (.bind f i)} : (deferred: component {j} of {clip P.pp 120}) = {clip b.val.pp}"
            (if lazyRefWritten2 P j then [] else
              [⟨"a borrow at a deferred type whose component is not a borrow type as written", where_⟩]) ++
            (if lazyRefWritten P j then [] else
              [⟨"(not the clause; R2's first wording) a borrow at a deferred type whose component is not the term &A", where_⟩]) ++
            (match lazyEval st f i with
              | some (.tRef _) => []
              | some T => [⟨"(not the clause) a borrow whose deferred type evaluates to a type that is not a borrow type", s!"{posName st.env (.bind f i)} : {clip T.pp 120} = {clip b.val.pp}"⟩]
              | none => [⟨"(not the clause) a borrow whose deferred type does not evaluate", s!"{posName st.env (.bind f i)} = {clip b.val.pp}"⟩])
      else []

/-- REPORT: a deferred call's record (`callTyLater`) whose function type is not written as one (the `let` then binds no
type and defers none: `LetCallInvU`'s gap, docs/31 D187). -/
def laterPi : Clause where
  name := "(report) a deferred call's record whose type is not written as a Π"
  report := true
  premises := [("a deferred call's record is set", fun st => st.callTyLater.isSome)]
  check st := match st.callTyLater with
    | some (P, _) => if piWritten P then [] else [⟨"a record not written as a Π", clip P.pp 160⟩]
    | none => []

/-! ### (EV) The entry condition on embedded values (lead73, docs/31 D385)

Every TERM the state holds (a closure's or a Π-type's code, a sealed program's text, a global function's `fix` term),
anywhere inside every value and type the kernel holds (Ω's values; the bindings' stored and deferred types; the unknowns'
types; the goal; the records; the globals), and every value embedded in such a term (`.val w`, `Term.valsOk`'s positions,
and those embedded in turn in the code of an embedded value), tested against each per-value clause of `Form.Inv`, as a
value in flight must meet it (the step for an embedded value, `StepVal`, returns it as it is). A REPORT: it lists what it
finds and fails nothing; the tests are kinds, each named by the clause it mirrors. -/

mutual
/-- The values embedded in the code anywhere inside a value (each `.val w` of a closure's or Π-type's code or a sealed
program's text, with those embedded in its own code in turn). -/
def codeVals : Value → List Value
  | .succ w | .tRef w | .borrow _ w | .gloan _ w => codeVals w
  | .tEq A a b => codeVals A ++ codeVals a ++ codeVals b
  | .clo cs t rd | .tPi cs t rd => codeValsList cs ++ termCodeVals t ++ codeValsRd rd
  -- a sealed program whose text holds a hole is never run while it does (`nfSealed`, D97): its text is not code yet
  | .sealed t => if t.hasLoanAtom then [] else termCodeVals t
  | .ind _ _ _ ps fs => codeValsList ps ++ codeValsList fs
  | .tInd _ fs => codeValsList fs
  | _ => []

def codeValsList : List Value → List Value
  | [] => []
  | v :: vs => codeVals v ++ codeValsList vs

def codeValsRd : List (DeclInfo × Value) → List Value
  | [] => []
  | (_, v) :: vs => codeVals v ++ codeValsRd vs

/-- The values embedded in a term (`Term.valsOk`'s positions), each followed by those inside its own code. -/
def termCodeVals : Term → List Value
  | .val w => w :: codeVals w
  | .assign _ t | .succ t | .ref t => termCodeVals t
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => termCodeVals t ++ termCodeVals u
  | .matchNat _ z s => termCodeVals z ++ termCodeVals s
  | .pi _ ds c => termCodeValsList ds ++ termCodeVals c
  | .fix _ _ ds c _ b => termCodeValsList ds ++ termCodeVals c ++ termCodeVals b
  | .call f as _ => termCodeVals f ++ termCodeValsList as
  | .eq a b c | .id a b c => termCodeVals a ++ termCodeVals b ++ termCodeVals c
  | .prim _ as | .tind _ as => termCodeValsList as
  | .ctor _ _ _ ps as => termCodeValsList ps ++ termCodeValsList as
  | .matchInd _ _ arms => termCodeValsArms arms
  | _ => []

def termCodeValsList : List Term → List Value
  | [] => []
  | t :: ts => termCodeVals t ++ termCodeValsList ts

def termCodeValsArms : List (Hint × Term) → List Value
  | [] => []
  | (_, t) :: ts => termCodeVals t ++ termCodeValsArms ts
end

/-- Every holder of code in the kernel, with where it is: Ω's values, the bindings' stored and deferred types, the
unknowns' types, the goal, the records, the globals (type, value, function term). -/
def codeHolders (st : MState) : List (String × List Value) :=
  ((posVals st.env).map fun (p, v) => (s!"Ω {posKind p}", codeVals v)) ++
  ((bindings st.env).flatMap fun (_, _, b) =>
    (match b.ty with | some T => [("a stored type", codeVals T)] | none => []) ++
    (match b.lazyTy with | some (P, ws, _) => [("a deferred type", codeVals P ++ codeValsList ws)] | none => [])) ++
  (st.absTy.toList.map fun T => ("an unknown's type", codeVals T)) ++
  (match st.goal with | some G => [("the goal", codeVals G)] | none => []) ++
  (st.refs.map fun (_, r) => ("a refinement", codeVals r)) ++
  (st.etaRefs.map fun (_, r) => ("an η record", codeVals r)) ++
  (st.neutrals.map fun (m, _) => ("a generalisation record", codeVals m)) ++
  (st.globals.map fun g => (s!"global {g.name}", codeVals g.ty ++ codeVals g.val ++
    (match g.fn? with | some t => termCodeVals t | none => [])))

/-- Every type the kernel holds, itself (not its code's embedded values): the bindings' stored and deferred types, the
unknowns' types, the goal, the records, the globals' types. -/
def typesHeld (st : MState) : List (String × Value) :=
  ((bindings st.env).flatMap fun (_, _, b) =>
    (match b.ty with | some T => [("a stored type", T)] | none => []) ++
    (match b.lazyTy with | some (P, _, _) => [("a deferred type", P)] | none => [])) ++
  (st.absTy.toList.map fun T => ("an unknown's type", T)) ++
  (match st.goal with | some G => [("the goal", G)] | none => []) ++
  (st.refs.map fun (_, r) => ("a refinement", r)) ++
  (st.etaRefs.map fun (_, r) => ("an η record", r)) ++
  (st.neutrals.map fun (m, _) => ("a generalisation record", m)) ++
  (st.globals.map fun g => (s!"a global's type", g.ty))

/-- A loan or mark at a `&`-sensitive position, in a recorded capture type, or anywhere inside a closure or Π-type
(`Value.loanMisplaced`, CleanDefs). -/
def loanMisplacedS (v : Value) : Bool :=
  v.anyAtom (fun
    | .tRef A => A.anyAtom isLoanAtom
    | .tInd _ ps => ps.any (·.anyAtom isLoanAtom)
    | .ind _ _ _ ps _ => ps.any (·.anyAtom isLoanAtom)
    | .tEq A a b => A.anyAtom isLoanAtom || a.anyAtom isLoanAtom || b.anyAtom isLoanAtom
    | _ => false) ||
  v.anyAtom (fun | .clo _ _ rd | .tPi _ _ rd => rd.any (·.2.anyAtom isLoanAtom) | _ => false) ||
  -- mc5, F8 (RULING-mc5-7): a closure or Π-type holds no loan or mark anywhere (`Value.closAny`, CleanDefs)
  v.anyAtom (fun
    | .clo cs t rd | .tPi cs t rd =>
      cs.any (·.anyAtom isLoanAtom) || t.anyAtom isLoanAtom || rd.any (·.2.anyAtom isLoanAtom)
    | _ => false)

/-- The per-value tests of `Form.Inv` at one embedded value (the kinds the report groups by). -/
def evTests (st : MState) (w : Value) : List String :=
  (if w.hasBorrow then ["(WF1) a borrow"] else []) ++
  (if !(outerLoans w).isEmpty then ["(WF2) a loan outside a sealed program"] else []) ++
  (if (w.anyAtom fun | .loan _ => true | _ => false) && (outerLoans w).isEmpty then
    ["(L) a loan inside a sealed program or code (no outer loan)"] else []) ++
  (if w.anyAtom (fun | .gloan _ _ => true | _ => false) then ["(L) a mark lent_l"] else []) ++
  (if w.anyAtom badCapture then ["(WF4) a bad capture or an open sealed program"] else []) ++
  (if refMisplaced w then ["(WF8) a misplaced &"] else []) ++
  (if loanMisplacedS w then ["(RefOk) a loan or mark at a &-sensitive position or a recorded type"] else []) ++
  (if w.anyAtom (bareCtor st.inds) then ["(WF10) a constructor value without its parameters"] else []) ++
  (if w.anyAtom (fun | .clo _ _ rd | .tPi _ _ rd => rd.any (·.2.anyAtom isLoanAtom) | _ => false) then
    ["(WF15) a recorded reading with a loan or mark"] else []) ++
  (if w.anyAtom (fun a => match a with | .sealed _ => !topHintFree st.inds a | _ => false) then
    ["(WF16) a sealed program whose tail reads the hint"] else []) ++
  (if w.anyAtom (dataCtorBad st.inds) then ["(N) a constructor of a Prop/undeclared/Nat declaration"] else []) ++
  (if absAbove st.absTy.size w then ["(WF6) an unknown at or above the counter"] else []) ++
  (if w.loans.any (· ≥ st.nextLoan) then ["(WF6) a label at or above the counter"] else [])

/-- REPORT (EV): every embedded value in every term the kernel holds, against `Inv`'s per-value clauses. -/
def embeddedVals : Clause where
  name := "(EV, report) a value embedded in a term the state holds breaks a per-value clause of Inv"
  report := true
  premises := [
    ("a term the state holds embeds a value", fun st => (codeHolders st).any fun (_, ws) => !ws.isEmpty),
    ("... a value other than ⋆", fun st => (codeHolders st).any fun (_, ws) => ws.any fun | .proof => false | _ => true),
    ("... in a stored or deferred type or an unknown's type", fun st => (codeHolders st).any fun (h, ws) =>
      (h == "a stored type" || h == "a deferred type" || h == "an unknown's type") && !ws.isEmpty),
    ("... in a closure's code held in Ω", fun st => (posVals st.env).any fun (_, v) =>
      v.anyAtom fun | .clo _ t _ => !(termCodeVals t).isEmpty | _ => false),
    ("a sealed program in Ω whose text holds a hole (not walked: never run while it does)", fun st =>
      (posVals st.env).any fun (_, v) => v.anyAtom fun | .sealed t => t.hasLoanAtom | _ => false)]
  check st := ((codeHolders st).flatMap fun (h, ws) => ws.flatMap fun w =>
    (evTests st w).map fun k => ⟨s!"{k}, embedded in code held by {if h.startsWith "global" then "a global" else h}", s!"{h}: {clip w.pp}"⟩) ++
    -- the TYPES themselves (a stuck block embeds the types of the places it takes, `closeBlock`): every per-value test
    ((typesHeld st).flatMap fun (h, T) =>
      (evTests st T).map fun k => ⟨s!"{k}, in a TYPE itself ({h})", s!"{h}: {clip T.pp}"⟩)

/-- The kind of an embedded value (what the census groups by). -/
def evKind : Value → String
  | .zero | .succ _ => "a number" | .unit => "()" | .gfn _ => "a global function" | .clo .. => "a closure"
  | .borrow .. => "a borrow" | .loan _ => "a loan" | .gloan .. => "a mark" | .bot => "⊥" | .abs _ => "an unknown"
  | .sealed _ => "a sealed program" | .proof => "⋆" | .ind .. => "a constructor value"
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => "a type"

/-- REPORT (EV census): what kinds of values the terms the state holds embed, and where. -/
def embeddedCensus : Clause where
  name := "(EV census, report) the kinds of values embedded in the terms the state holds"
  report := true
  check st := ((posVals st.env).flatMap fun (p, v) =>
      let inClo := v.anyAtom fun | .clo _ t _ => !(termCodeVals t).isEmpty | _ => false
      (codeVals v).map fun w => ⟨s!"{evKind w}, in code held by Ω {posKind p}{if inClo then " (a closure's code among them)" else ""}", s!"{clip v.pp 200} ∋ {clip w.pp 120}"⟩) ++
    ((codeHolders st).filter (fun (h, _) => !h.startsWith "Ω") |>.flatMap fun (h, ws) =>
      ws.map fun w => ⟨s!"{evKind w}, in code held by {if h.startsWith "global" then "a global" else h}", s!"{h} ∋ {clip w.pp 120}"⟩)

def clauses : List Clause :=
  [embeddedVals, embeddedCensus, kindTyped, laterPi,wf11, wf12, noopClause, wf1, wf2, wf3, wf4, wf6, wf8, wf9, wf10, tempTyped, tempShape, tempNoLoan,
   tempLive, marksLive, unknownTyped, valueFits, refHolds, arity, loansLive, loansLiveL', shapeFacts, hintFreeSealed, readingsLoanFree, ctorsData, proofCopy, dataNotProof, loanContentFits, typeNotProp, etaHintFree, etaNoSelf, etaOlder, recordNamesEmpty, readingsSorted, proofBindsC, plantedFill, plantedAbs, nonCopyProof, untypedBindings, openFields, droppedUnderOpen]

/-! ## The sweep -/

/-- A violation's example: the declaration (its source span, to pick the smallest), the located
term, and the state. -/
structure Example where
  depth : Nat := 0
  block : String
  decl : String
  size : Nat
  span : Loc
  loc : Loc
  exit : Bool
  detail : String
  state : String
deriving Inhabited

structure KindStat where
  states : Nat := 0
  exits : Nat := 0
  decls : Array String := #[]
  best : Option Example := none
deriving Inhabited

structure Stat where
  states : Nat := 0
  violating : Nat := 0
  premises : Array Nat
  kinds : Array (String × KindStat) := #[]
deriving Inhabited

/-- The source file of an `ochr` block (`Ochr/Prelude.lean` or under `Ochr/Examples/`), and its text. -/
def blockSource (block : String) : IO (Option String) := do
  let files ← (System.FilePath.mk "Ochr/Examples").walkDir
  for f in #[System.FilePath.mk "Ochr/Prelude.lean"] ++ files do
    if f.extension == some "lean" then
      let s ← IO.FS.readFile f
      if (s.splitOn s!"\nochr {block} ").length > 1 || (s.splitOn s!"\nochr {block}\n").length > 1 then return some s
  return none

/-- The text of the byte range `l` of `s`. -/
def slice (s : String) (l : Loc) : String :=
  String.fromUTF8! (s.toUTF8.extract l.start l.stop)

/-- Sweep the blocks; print the report; 0 iff every real clause holds on every state checked,
both planted clauses are reported, and every verdict is as expected. -/
def sweep (blocks : List (String × Block)) (deep : Bool := false) (deepPrivate : Bool := false) :
    IO UInt32 := do
  -- `--deep`: the states at call depth above 0 (`Config.recordDeep`) are the ones checked; the
  -- located states at depth 0 are recorded too, only to find each declaration's source
  let cfg : Config := { recordStates := true, recordDeep := deep, recordDeepPrivate := deepPrivate }
  let mut stats : Array Stat := (clauses.map fun c => ({ premises := c.premises.toArray.map fun _ => 0 } : Stat)).toArray
  let mut total := 0
  let mut entries := 0
  let mut decls := 0
  let mut rowsAll := 0
  let mut asExpected := 0
  let mut privateStates := 0
  let mut tailExits := 0
  -- (Δ↑) along each run, the table of unknowns never shrinks (docs/31 D58, `access_absTy`)
  let mut pairs := 0
  let mut shrank := 0
  let mut shrinkEx : Array String := #[]
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    for row in r.rows do
      rowsAll := rowsAll + 1
      if row.asExpected then asExpected := asExpected + 1
      -- on exit, an evaluated term's value is in flight: the state its rules see has it as a
      -- temporary of the top frame (the spine's `MState.withTemp`, State.lean). A tail term's
      -- exit is after its continuation (`checkTail`'s `k`), which consumed the result (returned
      -- it, checked it against the goal, dropped the frame): the result is in flight there with
      -- no record of it, so those states are counted and not checked.
      let tails := if deep then row.trace.filter (fun | .deep true none _ => true | _ => false)
        else row.trace.filter (fun | .state _ true none _ => true | _ => false)
      tailExits := tailExits + tails.size
      let locSts := row.trace.filterMap fun
        | .state l e v st => if e && v.isNone then none else some (l, e, st, v)
        | _ => none
      let sts := if !deep then locSts else row.trace.filterMap fun
        | .deep e v st => if e && v.isNone then none else some ((⟨0, 0⟩ : Loc), e, st, v)
        | _ => none
      if sts.isEmpty then continue
      for h : k in [1:sts.size] do
        let (_, _, p, _) := sts[k - 1]!
        let (lq, eq, q, _) := sts[k]!
        pairs := pairs + 1
        if q.absTy.size < p.absTy.size || q.nextAbs < p.nextAbs then
          shrank := shrank + 1
          if shrinkEx.size < 3 then
            shrinkEx := shrinkEx.push s!"{bn}.{row.name} at {repr lq} on {if eq then "exit" else "entry"}: absTy {p.absTy.size}→{q.absTy.size}, nextAbs {p.nextAbs}→{q.nextAbs}"
      decls := decls + 1
      let lo := locSts.foldl (fun a (l, _, _, _) => min a l.start) ((locSts[0]?.map (·.1.start)).getD 0)
      let hi := locSts.foldl (fun a (l, _, _, _) => max a l.stop) 0
      let key := s!"{bn}.{row.name}"
      for (l, e, st0, flight) in sts do
        let st := match flight with
          | some (v, T) => { st0 with env := st0.env.modify (st0.env.size - 1) fun fr =>
              { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T } }
          | none => st0
        total := total + 1
        if !e then entries := entries + 1
        if st.privateDepth > 0 then privateStates := privateStates + 1
        for h : ci in [0:clauses.length] do
          let c := clauses[ci]
          let mut s := stats[ci]!
          s := { s with states := s.states + 1 }
          for h : pi in [0:c.premises.length] do
            if c.premises[pi].2 st then s := { s with premises := s.premises.modify pi (· + 1) }
          -- a violation that only the value in flight makes is labelled so
          -- (the state the rules see is `st`, with it; `st0` is without it)
          let vs := c.check st
          let vs := if flight.isNone then vs else
            let vs0 := c.check st0
            vs.map fun x => if vs0.any (fun y => y.kind == x.kind && y.detail == x.detail) then x else
              { x with kind := x.kind ++ " [only with the exit's value in flight]" }
          if !vs.isEmpty then s := { s with violating := s.violating + 1 }
          for k in (vs.map (·.kind)).eraseDups do
            let idx := s.kinds.findIdx? (·.1 == k)
            let ks : KindStat := match idx with | some j => s.kinds[j]!.2 | none => {}
            let better : Bool := match ks.best with | some ex => decide (hi - lo < ex.size) | none => true
            let best : Option Example :=
              if better then
                some { depth := st.depth, block := bn, decl := row.name, size := hi - lo, span := Loc.mk lo hi, loc := l, exit := e
                       detail := "\n      ".intercalate ((vs.filter (·.kind == k)).map (·.detail))
                       state := ppState st }
              else ks.best
            let decls' := if ks.decls.contains key then ks.decls else ks.decls.push key
            let ks : KindStat := { states := ks.states + 1, exits := ks.exits + (if e then 1 else 0), decls := decls', best := best }
            s := { s with kinds := match idx with | some j => s.kinds.set! j (k, ks) | none => s.kinds.push (k, ks) }
          stats := stats.set! ci s
  IO.println s!"lake exe sweep{if deep then (if deepPrivate then " --deep-private" else " --deep") else ""} (dev tooling): {blocks.length} blocks, {rowsAll} verdicts, {asExpected} as expected with the flag on"
  if deep then
    IO.println s!"the states checked are those at call depth above 0 (a callee's body, a sealed program's re-run){if deepPrivate then ", inside private copies too" else ", outside private copies"}"
  IO.println s!"states checked: {total} ({entries} on entry, {total - entries} on exit; {privateStates} inside a private copy) in {decls} declarations; not checked: {tailExits} tail terms' exits"
  IO.println s!"(Δ↑) consecutive recorded states of one run: {pairs}; where the table of unknowns shrank: {shrank}"
  for x in shrinkEx do IO.println s!"   {x}"
  let mut ok := asExpected == rowsAll
  for h : ci in [0:clauses.length] do
    let c := clauses[ci]
    let s := stats[ci]!
    IO.println ""
    IO.println s!"== {c.name}"
    IO.println s!"   states checked: {s.states}; states with a violation: {s.violating}"
    for h : pi in [0:c.premises.length] do
      IO.println s!"   premise \"{c.premises[pi].1}\": {s.premises[pi]!} states"
    if s.kinds.isEmpty then
      IO.println s!"   violations: none"
      if c.planted then
        IO.println "   PLANTED CLAUSE NOT REPORTED: the sweep is vacuous"
        ok := false
    else
      if c.planted then IO.println "   (planted: violations expected)"
      else if c.report then IO.println "   (a report: its cases are listed, not violations)"
      else ok := false
      for (k, ks) in s.kinds do
        IO.println s!"   VIOLATED: {k}: {ks.states} states ({ks.states - ks.exits} on entry, {ks.exits} on exit), in {ks.decls.size} declarations: {", ".intercalate (ks.decls.toList.take 8)}{if ks.decls.size > 8 then ", …" else ""}"
        if let some ex := ks.best then
          if deep then
            IO.println s!"     smallest: {ex.block}.{ex.decl} ({ex.size} bytes), at call depth {ex.depth}, on {if ex.exit then "exit" else "entry"} of an evaluation"
          else
            IO.println s!"     smallest: {ex.block}.{ex.decl} ({ex.size} bytes), at the term {repr ex.loc} on {if ex.exit then "exit" else "entry"}"
          IO.println s!"      {ex.detail}"
          if !c.planted && !c.report then
            match ← blockSource ex.block with
            | some src =>
              if !deep then IO.println s!"     source of the term:\n{slice src ex.loc}"
              IO.println s!"     source of the declaration's body:\n{slice src ex.span}"
            | none => IO.println "     (source file not found)"
            IO.println s!"     state:\n{ex.state}"
  IO.println ""
  IO.println (if ok then "sweep: every real clause holds on every state; both planted clauses reported" else "sweep: FAILED (see above)")
  return if ok then 0 else 1

/-! ## Do ends create unknowns or records? (docs/31 D35)

From every recorded state, end each live borrow (`Machine.endBorrow`, as the checker would there)
and compare the state's unknowns and records before and after: `nextAbs`, `absTy`, `neutrals`,
`etaRefs`, `refs`. An end substitutes the borrow's content into every sealed program holding its
loan, and a changed sealed program re-runs (`nfSealed`, whose `restoreKeep` keeps the unknowns'
types and the generalisation and η records of the run, D37); with `typing` on it also checks the
content against a dependent borrow type (`repackCheck`). Counted: the ends run, those that touched
a sealed program holding the loan (the premise: a re-run), those that failed or ran out of fuel,
and those after which the state has more unknowns or records. -/

/-- Some sealed program inside `v` holds a loan of `l`. -/
def sealedHolds (l : Nat) (v : Value) : Bool :=
  v.anyAtom fun | .sealed t => t.anyAtom (· == .loan l) | _ => false

structure EndStat where
  states : Nat := 0
  ends : Nat := 0
  reruns : Nat := 0
  failed : Nat := 0
  grew : Nat := 0
  grewRecords : Nat := 0
  grewReferenced : Nat := 0
  grewRerun : Nat := 0
  grewTyping : Nat := 0
  grewDecls : Array String := #[]
  examples : Array String := #[]
  shrank : Nat := 0
  accesses : Nat := 0
  accFailed : Nat := 0
  accGrew : Nat := 0
  accShrank : Nat := 0
  shrinkEx : Array String := #[]

/-- Some unknown at or above `n` occurs in a value of Ω, a stored or deferred type, the goal, or a
record: the syntactic `MState.Refd` of a new unknown (its types' dependencies aside). -/
def refdAbove (st : MState) (n : Nat) : Bool :=
  let a := absAbove n
  (posVals st.env).any (fun (_, v) => a v) ||
  (bindings st.env).any (fun (_, _, b) => (b.ty.map a).getD false ||
    (match b.lazyTy with | some (P, ws, _) => a P || ws.any a | none => false)) ||
  (st.goal.map a).getD false ||
  st.neutrals.any (fun (v, σ) => a v || σ ≥ n) || st.etaRefs.any (fun (σ, v) => a v || σ ≥ n) ||
  st.refs.any (fun (σ, v) => a v || σ ≥ n)

def endProbe (blocks : List (String × Block)) : IO UInt32 := do
  let cfg : Config := { recordStates := true }
  let mut S : EndStat := {}
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    for row in r.rows do
      for e in row.trace do
        let .state _ _ _ st := e | continue
        S := { S with states := S.states + 1 }
        -- (Δ↑) an access of each variable of the top frame: the table of unknowns never shrinks
        let nv := match st.env.back? with | some fr => fr.binds.size | none => 0
        for i in List.range nv do
          S := { S with accesses := S.accesses + 1 }
          match (runMachine (do Ochr.accessPath 100000 (.var i); Ochr.accessInside 100000 (.var i)) st 100000).1 with
          | .ok () st' =>
            if st'.absTy.size < st.absTy.size || st'.nextAbs < st.nextAbs ||
                st'.neutrals.length < st.neutrals.length || st'.etaRefs.length < st.etaRefs.length ||
                st'.refs.length < st.refs.length then
              S := { S with accShrank := S.accShrank + 1 }
              if S.shrinkEx.size < 3 then
                S := { S with shrinkEx := S.shrinkEx.push s!"{bn}.{row.name}: access of variable {i}: absTy {st.absTy.size}→{st'.absTy.size}" }
            if st'.absTy.size != st.absTy.size then S := { S with accGrew := S.accGrew + 1 }
          | _ => S := { S with accFailed := S.accFailed + 1 }
        for l in liveLabels st.env do
          let rerun := (posVals st.env).any fun (_, v) => sealedHolds l v
          S := { S with ends := S.ends + 1, reruns := S.reruns + (if rerun then 1 else 0) }
          match (runMachine (Ochr.endBorrow 100000 l) st 100000).1 with
          | .ok () st' =>
            if st'.absTy.size < st.absTy.size || st'.nextAbs < st.nextAbs ||
                st'.neutrals.length < st.neutrals.length || st'.etaRefs.length < st.etaRefs.length ||
                st'.refs.length < st.refs.length then
              S := { S with shrank := S.shrank + 1 }
              if S.shrinkEx.size < 3 then
                S := { S with shrinkEx := S.shrinkEx.push s!"{bn}.{row.name}: ending {l}: absTy {st.absTy.size}→{st'.absTy.size}" }
            let grew := st'.nextAbs != st.nextAbs || st'.absTy.size != st.absTy.size ||
              st'.neutrals.length != st.neutrals.length || st'.etaRefs.length != st.etaRefs.length ||
              st'.refs.length != st.refs.length
            if grew then
              let recs := st'.neutrals.length != st.neutrals.length || st'.etaRefs.length != st.etaRefs.length ||
                st'.refs.length != st.refs.length
              let key := s!"{bn}.{row.name}"
              S := { S with grew := S.grew + 1, grewRecords := S.grewRecords + (if recs then 1 else 0)
                            grewReferenced := S.grewReferenced + (if refdAbove st' st.nextAbs then 1 else 0)
                            grewRerun := S.grewRerun + (if rerun then 1 else 0)
                            grewTyping := S.grewTyping + (if st.typing then 1 else 0)
                            grewDecls := if S.grewDecls.contains key then S.grewDecls else S.grewDecls.push key }
              if S.examples.size < 5 then
                let msg := s!"{bn}.{row.name}: ending {l}: nextAbs {st.nextAbs}→{st'.nextAbs}, absTy {st.absTy.size}→{st'.absTy.size}, neutrals {st.neutrals.length}→{st'.neutrals.length}, etaRefs {st.etaRefs.length}→{st'.etaRefs.length}, refs {st.refs.length}→{st'.refs.length} (re-run: {rerun})\n{ppState st}"
                S := { S with examples := S.examples.push msg }
          | _ => S := { S with failed := S.failed + 1 }
  IO.println s!"end probe (dev tooling): {blocks.length} blocks, {S.states} states, {S.ends} ends run, {S.reruns} touching a sealed program that holds the loan, {S.failed} failed or out of fuel"
  IO.println s!"ends after which the state has more unknowns or records: {S.grew} (with more records: {S.grewRecords}; a new unknown referenced after: {S.grewReferenced}; touching a re-run: {S.grewRerun}; with typing on: {S.grewTyping}), in {S.grewDecls.size} declarations: {", ".intercalate S.grewDecls.toList}"
  IO.println s!"(Δ↑) ends after which the table of unknowns or a record list shrank: {S.shrank}"
  IO.println s!"(Δ↑) accesses of a top-frame variable run: {S.accesses} ({S.accFailed} failed or out of fuel); after which the table grew: {S.accGrew}; shrank, or a record list did: {S.accShrank}"
  for x in S.shrinkEx do IO.println s!"   {x}"
  for x in S.examples do IO.println x
  return 0

/-! ## `--pushes`: every push of a temporary, at every call depth

The recorded states are only those at located terms at call depth 0, so the clauses above never
see a callee's body, a sealed program's re-run or the checker's own scaffolding (a stuck block's
call). `--pushes` runs every block with `Config.recordPushes`, which logs every temporary pushed
with no stored type in a typed run, or holding a borrow with none (`LogEntry.push`), wherever it
happens, and counts them by push site. A push with no stored type in a typed run, other than of
`⋆`, is a violation of D104; a borrow held with none in an untyped run is reported, not a
violation (D82's laziness computes no type there). -/

def pushes (blocks : List (String × Block)) : IO UInt32 := do
  let cfg : Config := { recordPushes := true }
  let mut counts : Array (String × Nat × String) := #[]
  let mut bad := 0
  let mut rowsAll := 0
  let mut asExpected := 0
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000
    for row in r.rows do
      rowsAll := rowsAll + 1
      if row.asExpected then asExpected := asExpected + 1
      for e in row.trace do
        if let .push site typing v depth := e then
          let viol := typing && v != .proof
          if viol then bad := bad + 1
          let k := s!"{if viol then "VIOLATION, " else ""}{site}: {if typing then "a typed run" else "an untyped run"}, {if v.isBorrow then "a borrow" else if v == .proof then "⋆" else "a value"} with no stored type, at {if depth == 0 then "call depth 0" else "call depth > 0"}"
          match counts.findIdx? (·.1 == k) with
          | some j => counts := counts.modify j fun (k, n, ex) => (k, n + 1, ex)
          | none => counts := counts.push (k, 1, s!"{bn}.{row.name}")
  IO.println s!"lake exe sweep --pushes (dev tooling): {blocks.length} blocks, {rowsAll} verdicts, {asExpected} as expected with the flag on"
  for (k, n, ex) in counts.qsort (fun a b => a.1 < b.1) do
    IO.println s!"  {n}\t{k} (first in {ex})"
  let ok := bad == 0 && asExpected == rowsAll
  IO.println (if ok then "sweep --pushes: no temporary but ⋆ pushed with no stored type in a typed run" else s!"sweep --pushes: FAILED ({bad} pushes with no stored type in a typed run)")
  return if ok then 0 else 1

/-! ## `--readings`: the reading and the run at every binding (lead66, dev tooling)

Every binding of every frame, at every recorded state (the located states at call depth 0 and,
with `recordDeep`/`recordDeepPrivate`, every evaluation at call depth above 0, private copies
included), compared with its declared reading as `readingAgrees` (D131) compares a typed binding:
the class the reading gives it (a proof, a type, data) against the class of the value it holds.
Reported, never a verdict. -/

/-- `placesIn` with the `.proj` view of a first-constructor value's fields too (`stepV`'s `.proj i`). -/
def placesInP (q : Place) : Value → Nat → List (Place × Value)
  | v, 0 => [(q, v)]
  | v, n + 1 => (q, v) :: match v with
    | .gloan _ w => (placesInP q w n).drop 1
    | .borrow _ w => placesInP (.deref q) w n
    | .ind t c _ _ fs => (fs.zipIdx).flatMap fun (w, i) =>
        placesInP (.field ⟨t, c, i, ""⟩ q) w n ++ (if c == 0 then placesInP (.proj i q) w n else [])
    | _ => []

def topPlacesP (st : MState) : List (Place × Value) :=
  match st.env.back? with
  | some fr => (List.range fr.binds.size).flatMap fun o => placesInP (.var o) (fr.binds[fr.binds.size - 1 - o]!).val 8
  | none => []

partial def declFull : DeclInfo → String
  | .ind n args => s!"{n}({", ".intercalate (args.map declFull)})"
  | .alt ds => s!"alt[{", ".intercalate (ds.map declFull)}]"
  | .ref a => s!"&{declFull a}"
  | .pi c => s!"pi({declFull c})"
  | d => declStr d

def readClass : DeclInfo → Option Nat
  | .any | .conflict => none
  | d => some (if d.isProof then 0 else if d matches .sort _ then 2 else 1)

def unmark : Value → Value
  | .gloan _ w => unmark w
  | v => v

def isTypeVal : Value → Bool
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => true
  | _ => false

def isDataVal : Value → Bool
  | .zero | .succ _ | .unit | .ind .. | .gfn _ | .clo .. | .borrow .. => true
  | _ => false

def readingViols (st : MState) (b : Binding) : List String :=
  let v := unmark b.val
  match readClass b.decl with
  | none => []
  | some rd =>
    (if v == .proof && rd == 1 then ["K1 ⋆ at a reading of data"] else []) ++
    (if v == .proof && rd == 2 then ["K2 ⋆ at a reading of a type"] else []) ++
    (if rd == 0 && !(v matches .proof | .abs _ | .sealed _) then [s!"K3 a reading of a proof holds {valHead v}"] else []) ++
    (match b.decl with
      | .ind n _ => if (st.inds.find? (·.name == n)).isSome && !fitsInd n b.val then [s!"K4 a reading of inductive {n} holds {valHead v}"] else []
      | _ => []) ++
    (if rd == 2 && isDataVal v then [s!"K5 a reading of a type holds {valHead v}"] else []) ++
    (if rd == 1 && isTypeVal v then ["K6 a reading of data holds a type"] else [])

/-- A place's key: every step spelled out (a field by its inductive, constructor and index). -/
def placeKey : Place → String
  | .var i => s!"#{i}"
  | .deref q => s!"*({placeKey q})"
  | .proj i q => s!"{placeKey q}.{i}"
  | .field g q => s!"{placeKey q}.{g.ty}:{g.ctor}:{g.idx}"

/-- The door's test at one place: the reading `r` of a place and the value `w` there. -/
def doorAt (st : MState) (r : DeclInfo) (w : Value) : List String :=
  let u := unmark w
  if r matches .any | .conflict then [] else
  (if u == .proof && !r.isProof then [s!"D1 the token at a reading that is not a proof ({declStr r})"] else []) ++
  (if r.isProof && !(u matches .proof | .abs _ | .sealed _ | .bot) then [s!"D2 a reading of a proof holds {valHead u}"] else []) ++
  (match r with
    | .ind n _ => if (st.inds.find? (·.name == n)).isSome && !fitsInd n w then [s!"D3 a reading of inductive {n} holds {valHead u}"] else []
    | .alt ds =>
      let ok := match u with
        | .bot | .abs _ | .sealed _ | .loan _ => true
        | .unit => ds.any (· matches .unit)
        | .ind m _ _ _ _ => ds.any fun | .ind n _ => n == m | _ => false
        | _ => false
      if ok then [] else [s!"D4 a reading of alternatives {declStr r} holds {valHead u}"]
    | _ => [])

/-- The door at every place under a binding (`placesInP` from `var 0`), each place read by the checker's
own `placeDecl` from the binding's reading alone (the scope `[b.decl]`); readings cached by (reading, place). -/
def doorViols (st : MState) (b : Binding) (cache : Std.HashMap String DeclInfo) :
    List (String × String) × Std.HashMap String DeclInfo := Id.run do
  let mut cache := cache
  let mut out : List (String × String) := []
  for (q, w) in placesInP (.var 0) b.val 8 do
    let viaProj := (placeKey q).any (· == '.') && !((placeKey q).splitOn "." |>.drop 1 |>.all (·.contains ':'))
    let r? : Option DeclInfo ← if q matches .var _ then pure (some b.decl) else do
      let key := s!"{declFull b.decl}|{placeKey q}"
      match cache.get? key with
      | some d => pure (some d)
      | none =>
        match (runMachine (withLive false (Ochr.placeDecl 1000 [b.decl] q)) st 100000).1 with
        | .ok d _ => cache := cache.insert key d; pure (some d)
        | _ => pure none
    match r? with
    | some r => out := out ++ ((doorAt st r w).filter (fun k => !viaProj || k.startsWith "D3")).map fun k => (if viaProj then "P" ++ k else k, placeKey q)
    | none => out := out ++ [("D? placeDecl failed", placeKey q)]
  return (out, cache)

def door (blocks : List (String × Block)) (priv : Bool) : IO UInt32 := do
  let cfg : Config := { recordStates := true, recordDeep := true, recordDeepPrivate := priv }
  let mut mat : Std.HashMap String Nat := {}
  let mut seen : Std.HashMap String Nat := {}
  let mut order : Array String := #[]
  let mut states := 0
  let mut rowsAll := 0
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    let mut cache : Std.HashMap String DeclInfo := {}
    for row in r.rows do
      rowsAll := rowsAll + 1
      let acc := match row.verdict with | .accepted => "ACCEPTED" | .rejected .. => "rejected" | _ => "undecided"
      for e in row.trace do
        let st? : Option MState := match e with
          | .state _ _ _ st => some st
          | .deep _ _ st => some st
          | _ => none
        let some st := st? | continue
        states := states + 1
        for (f, i, bd) in bindings st.env do
          let (vs, c') := doorViols st bd cache
          cache := c'
          if st.depth > 0 && st.privateDepth == 0 then
            for (q, w) in placesIn (.var 0) bd.val 8 do
              let r? := if q matches .var _ then some bd.decl else cache.get? s!"{declFull bd.decl}|{placeKey q}"
              if let some r := r? then
                let rk := if r.isProof then "proof" else match r with | .ind .. => "ind" | .alt _ => "alt" | _ => ""
                if rk != "" then
                  let mk := s!"{rk} / {valHead (unmark w)}{if w matches .gloan .. then " (under a mark)" else ""} / {if q matches .var _ then "root" else "below"}"
                  mat := mat.insert mk (mat.getD mk 0 + 1)
          for (k, q) in vs do
            let key := s!"{k} | {acc} {bn}.{row.name} | {bd.hint.name} : {declStr bd.decl} at {q}"
            match seen.get? key with
            | some n => seen := seen.insert key (n + 1)
            | none =>
              seen := seen.insert key 1
              let frames := ", ".intercalate (st.env.toList.map fun fr => "[" ++ " ".intercalate (fr.binds.toList.map (·.hint.name)) ++ "]")
              let lazy := match bd.lazyTy with | some (P, ws, j) => s!" lazy component {j} of {clip P.pp 200} at {clip (", ".intercalate (ws.map Value.pp)) 200}" | none => ""
              order := order.push (key ++ s!"\n      first at depth {st.depth}, typing {st.typing}, private {st.privateDepth}, binding {f}.{i} of {st.env.size} frames {frames}, reading {declFull bd.decl}, ty {clip ((bd.ty.map Value.pp).getD (if bd.lazyTy.isSome then "(deferred)" else "none")) 100}{lazy}, holds {clip bd.val.pp 160}")
  IO.println s!"lake exe sweep --door{if priv then "-private" else ""}: {blocks.length} blocks, {rowsAll} rows, {states} states"
  for key in order.qsort (· < ·) do
    IO.println s!"  [{seen.getD ((key.splitOn "\n").head!) 0}] {key}"
  for (k, n) in mat.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    at call depth > 0, outside private copies: reading / value / where {k}: {n}"
  IO.println s!"sweep --door: {order.size} distinct violations"
  return 0

/-! ## `--fields`: a sub-place's reading against its field's own type (lead71, L4; dev tooling)

At every place under a binding of the top frame of every recorded state at call depth above 0
outside private copies (a body run in place, a sealed program's re-run: the unchecked frames), for
each place that is a FIELD of a constructor value `C(ps; fs)`: the class of the reading the checker
gives the place from the BINDING's reading alone (`placeDecl` in the scope `[b.decl]`: `fieldIsProof`,
`fieldAt`), against the class of the field's own type at the value's recorded parameters and its
earlier fields (`fieldTypesOf d ps c fs`, classed by the checker's `isPropV` and the head). That type
is the checker-side stand-in for the reference's field type there (`dm.fieldTyR d r c i earlier`, at
the record `r` the meanings of `ps`): the same declared field term, evaluated at values that mean
the reference's record and earlier fields. L4 asks: a reading `ind n` at a field whose type is `n`'s;
a reading of a proof at a field whose type is a proposition. -/

def rdClass (r : DeclInfo) : String :=
  if r.isProof then "proof" else match r with
  | .ind n _ => s!"ind {n}"
  | .alt ds => s!"alt[{",".intercalate (ds.map fun | .ind n _ => n | d => declStr d)}]"
  | .sort _ => "sort" | .ref _ => "ref" | .unit => "unit" | .pi _ => "pi(data)" | .other => "other"
  | .any => "any" | .conflict => "conflict" | .prop => "proof"

/-- The class of a field's type value: a proposition by the checker's own `isPropV`, else its head. -/
def tyClass (T : Value) : M String := do
  if ← isPropV 1000 T then return "proof"
  pure <| match T with
  | .tInd n _ => s!"ind {n}"
  | .tRef _ => "ref" | .tNat => "nat" | .tUnit => "unit" | .tPi .. => "pi"
  | .sort _ => "sort" | .abs _ => "unknown" | .sealed _ => "sealed" | .tEq .. => "eq"
  | v => s!"not-a-type {valHead v}"

/-- Every field place under a value (through marks and borrowed contents; `.proj` views at a first
constructor too), with the parent constructor value's declaration name, constructor, record,
fields and the field's index. -/
def fieldPlaces (q : Place) : Value → Nat → List (Place × Value × String × Nat × List Value × List Value × Nat)
  | _, 0 => []
  | .gloan _ w, n + 1 => fieldPlaces q w n
  | .borrow _ w, n + 1 => fieldPlaces (.deref q) w n
  | .ind t c _ ps fs, n + 1 => (fs.zipIdx).flatMap fun (w, i) =>
      let qf : Place := .field ⟨t, c, i, ""⟩ q
      let qp : Place := .proj i q
      [(qf, w, t, c, ps, fs, i)] ++ fieldPlaces qf w n ++
        (if c == 0 then [(qp, w, t, c, ps, fs, i)] ++ fieldPlaces qp w n else [])
  | _, _ => []

/-- lead121 (FS01): `Steps.GrainOk`'s mirror at the scope `sc` (the binding's reading as variable 0, as the mode reads
it): every field or projection step's prefix read (`placeDecl`, not live) as an inductive of the state with exactly one
constructor, every `*` step's prefix read as a borrow (`StepOk`). -/
partial def grainOkE (st : MState) (sc : List DeclInfo) : Place → Bool
  | .var _ => true
  | .deref p => grainOkE st sc p && (match (runMachine (withLive false (Ochr.placeDecl 1000 sc p)) st 100000).1 with
      | .ok (.ref _) _ => true | _ => false)
  | .proj _ p | .field _ p => grainOkE st sc p && (match (runMachine (withLive false (Ochr.placeDecl 1000 sc p)) st 100000).1 with
      | .ok (.ind n _) _ => (st.inds.find? (·.name == n)).any (·.ctors.length == 1) | _ => false)

def fields (blocks : List (String × Block)) (priv : Bool) : IO UInt32 := do
  let cfg : Config := { recordStates := true, recordDeep := true, recordDeepPrivate := priv }
  -- lead121 (FS01): the shadow's counts (field places compared; violations of (a)'s and (b)'s shadows; at accepted programs)
  let mut fsTested := 0
  let mut fsViol := 0
  let mut fsA := 0
  let mut fsB := 0
  let mut fsAcc := 0
  let mut seen : Std.HashMap String Nat := {}
  let mut order : Array String := #[]
  let mut mat : Std.HashMap String Nat := {}
  let mut states := 0
  let mut rowsAll := 0
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    let mut rcache : Std.HashMap String DeclInfo := {}
    let mut tcache : Std.HashMap String (Except String (List String)) := {}
    for row in r.rows do
      rowsAll := rowsAll + 1
      let acc := match row.verdict with | .accepted => "ACCEPTED" | .rejected .. => "rejected" | _ => "undecided"
      for e in row.trace do
        let st? : Option MState := match e with
          | .state _ _ _ st => some st
          | .deep _ _ st => some st
          | _ => none
        let some st := st? | continue
        unless st.depth > 0 && (priv || st.privateDepth == 0) do continue
        states := states + 1
        let some fr := st.env.back? | continue
        for bd in fr.binds.toList do
          for (q, w, t, c, ps, fs, i) in fieldPlaces (.var 0) bd.val 8 do
            let viaProj := (placeKey q).any (· == '.') && !((placeKey q).splitOn "." |>.drop 1 |>.all (·.contains ':'))
            let rkey := s!"{declFull bd.decl}|{placeKey q}"
            let rd? : Option DeclInfo ← match rcache.get? rkey with
              | some d => pure (some d)
              | none => match (runMachine (withLive false (Ochr.placeDecl 1000 [bd.decl] q)) st 100000).1 with
                | .ok d _ => rcache := rcache.insert rkey d; pure (some d)
                | _ => pure none
            if rd?.isNone then
              mat := mat.insert "placeDecl failed" (mat.getD "placeDecl failed" 0 + 1)
              continue
            let rd := rd?.getD .any
            let some d := st.inds.find? (·.name == t) | continue
            if ps.length != d.params.length then
              let k := s!"{rdClass rd |>.takeWhile (· != ' ')} / no record"
              mat := mat.insert k (mat.getD k 0 + 1)
              continue
            let tkey := s!"{t}|{c}|{", ".intercalate (ps.map Value.pp)}" ++ (if d.dependent c then s!"|{", ".intercalate (fs.map Value.pp)}" else "")
            let tys ← match tcache.get? tkey with
              | some x => pure x
              | none =>
                let x := match (runMachine (do
                    let Ts ← Ochr.fieldTypesOf 1000 d ps c fs
                    Ts.mapM fun (_, T) => do pure s!"{← tyClass T}\t{clip T.pp 100}")
                    { st with tailDecl := none, headEval := false, tailNext := false, deferCallTy := false, wantTy := false } 1000000).1 with
                  | .ok cs _ => .ok cs
                  | .fail (.error m _) => .error s!"fail {clip m 120}"
                  | .fail (.stuck _) => .error "stuck"
                  | .exhausted m => .error s!"exhausted {m}"
                -- a failure is not cached: a loan whose borrow is in flight at one state is in Ω at the next
                if x matches .ok _ then tcache := tcache.insert tkey x
                pure x
            match tys with
            | .error m =>
              let k := s!"{rdClass rd |>.takeWhile (· != ' ')} / field type failed"
              mat := mat.insert k (mat.getD k 0 + 1)
              let key := s!"F? the field type failed | {acc} {bn}.{row.name} | {t}.{c}.{i}: {m}"
              seen := seen.insert key (seen.getD key 0 + 1)
              if seen.getD key 0 == 1 then order := order.push key
            | .ok cls =>
              let ent := cls.getD i "?\t?"
              let tc := (ent.splitOn "\t").headD "?"
              let Tpp := (ent.splitOn "\t").getD 1 "?"
              let rc := rdClass rd
              let same := if rc == tc then "same" else "differ"
              let mk := s!"{if viaProj then "proj" else "field"} {rc.takeWhile (· != ' ')}/{tc.takeWhile (· != ' ')} {same} (value {valHead (unmark w)})"
              mat := mat.insert mk (mat.getD mk 0 + 1)
              -- lead121 (FS01): `TableSoundBelowG`'s checker-side SHADOW: (a) a reading `ind n`, `n` declared, at a field
              -- whose checker type is not `n`'s; (b) ON THE JOIN'S GRAIN (`grainOkE`), a field whose checker type is a
              -- proposition read as no copy (`declCopy`, the table's `copy`)
              fsTested := fsTested + 1
              let aBad := match rd with
                | .ind n _ => st.inds.any (·.name == n) && tc != s!"ind {n}"
                | _ => false
              let bBad := tc == "proof" && grainOkE st [bd.decl] q &&
                ((runMachine (declCopy 1000 rd) st 100000).1 matches .ok false _)
              if aBad || bBad then
                fsViol := fsViol + 1
                if aBad then fsA := fsA + 1
                if bBad then fsB := fsB + 1
                if acc == "ACCEPTED" then fsAcc := fsAcc + 1
              let viol : List String :=
                (if rc.startsWith "ind " && rc != tc then [s!"L4i a reading {rc} at a field of type class {tc}"] else []) ++
                (if rc == "proof" && tc != "proof" then [s!"L4p a reading of a proof at a field of type class {tc}"] else []) ++
                (if tc == "proof" && rc != "proof" && !(rd matches .any | .conflict) then [s!"L4c a field of a proposition read {rc}"] else []) ++
                (if rc == "unit" && tc != "unit" then [s!"L4u a reading unit (η) at a field of type class {tc}"] else []) ++
                (match rd, tc.startsWith "ind " with
                  | .alt ds, true => if ds.any (fun | .ind n _ => s!"ind {n}" == tc | _ => false) then [] else [s!"L4a alternatives {rc} at a field of type {tc}"]
                  | _, _ => [])
              for k in viol do
                let key := s!"{if viaProj then "P" else ""}{k} | {acc} {bn}.{row.name} | {bd.hint.name} : {declFull bd.decl} at {placeKey q}"
                match seen.get? key with
                | some n => seen := seen.insert key (n + 1)
                | none =>
                  seen := seen.insert key 1
                  order := order.push (key ++ s!"\n      first at depth {st.depth}, typing {st.typing}, private {st.privateDepth}; field {i} of {t}.{c} at record ({clip (", ".intercalate (ps.map Value.pp)) 120}); field type {Tpp}; reading {declFull rd}; holds {clip w.pp 120}; binding holds {clip bd.val.pp 160}")
  IO.println s!"lake exe sweep --fields{if priv then "-private" else ""}: {blocks.length} blocks, {rowsAll} rows, {states} states"
  for key in order.qsort (· < ·) do
    IO.println s!"  [{seen.getD ((key.splitOn "\n").head!) 0}] {key}"
  for (k, n) in mat.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    view reading/type agreement (value): {k}: {n}"
  -- lead121 (FS01): the mode records no coverage (no GATED class): its violations are counted at accepted programs
  IO.println s!"FS01 TableSoundBelowG (checker half): tested {fsTested}, violated {fsViol}, at accepted programs {fsAcc} (A SHADOW, NOT the fact as stated: the checker's own field types at the recorded parameters stand for the reference's types; (a) a reading ind n of a declared n at a field of another type: {fsA}; (b) on the join's grain, a field of a proposition read as no copy: {fsB}; every field place under every top-frame binding of every recorded state at call depth > 0{if priv then "" else ", outside private copies"}; coverage unknown to the mode)"
  IO.println s!"sweep --fields: {order.size} distinct entries"
  return 0

def readings (blocks : List (String × Block)) (priv : Bool) (places : Bool := false) (dump : Bool := false) : IO UInt32 := do
  let cfg : Config := { recordStates := true, recordDeep := true, recordDeepPrivate := priv }
  let mut seen : Std.HashMap String Nat := {}
  let mut order : Array String := #[]
  let mut mat : Std.HashMap String Nat := {}
  let mut states := 0
  let mut rowsAll := 0
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    for row in r.rows do
      rowsAll := rowsAll + 1
      let acc := match row.verdict with | .accepted => "ACCEPTED" | .rejected .. => "rejected" | _ => "undecided"
      for e in row.trace do
        let st? : Option MState := match e with
          | .state _ _ _ st => some st
          | .deep _ _ st => some st
          | _ => none
        let some st := st? | continue
        states := states + 1
        if places && st.depth > 0 && st.privateDepth == 0 then
          for (q, v) in topPlacesP st do
            if q matches .var _ then continue
            let d? := declAt st q
            if let some d := d? then
              let fake : Binding := { hint := ⟨"place"⟩, ty := none, val := v, decl := d }
              for k in readingViols st fake do
                let key := s!"P{k} | {acc} {bn}.{row.name} | place under {q.root} : {declStr d}"
                match seen.get? key with
                | some n => seen := seen.insert key (n + 1)
                | none =>
                  seen := seen.insert key 1
                  let rootB := match st.env.back? with
                    | some fr => (fr.binds[fr.binds.size - 1 - q.root]?.map fun (b : Binding) => s!"{b.hint.name} : {declStr b.decl}, ty {clip ((b.ty.map Value.pp).getD "none") 100} = {clip (Value.pp b.val) 200}").getD "?"
                    | none => "?"
                  order := order.push (key ++ s!"\n      first at depth {st.depth}, typing {st.typing}, place {q.pp []}, holds {clip v.pp 120}; root {rootB}")
        if dump then
          for (f, i, bd) in bindings st.env do
            let dk := s!"DUMP {acc} {bn}.{row.name} d{st.depth} t{st.typing} p{st.privateDepth} | {bd.hint.name} : {declStr bd.decl} = {valHead (unmark bd.val)} ({clip (Value.pp bd.val) 60}) ty {clip ((bd.ty.map Value.pp).getD (if bd.lazyTy.isSome then "(deferred)" else "none")) 60}"
            if !(seen.contains dk) then
              seen := seen.insert dk 1
              order := order.push dk
        for (f, i, bd) in bindings st.env do
          let ck := s!"{(readClass bd.decl).map toString |>.getD "-"}/{valHead (unmark bd.val)}/{if st.depth > 0 then "deep" else "d0"}"
          mat := mat.insert ck (mat.getD ck 0 + 1)
          for k in readingViols st bd do
            let key := s!"{k} | {acc} {bn}.{row.name} | {bd.hint.name} : {declStr bd.decl} (proof flag {bd.proof})"
            match seen.get? key with
            | some n => seen := seen.insert key (n + 1)
            | none =>
              seen := seen.insert key 1
              order := order.push (key ++ s!"\n      first at depth {st.depth}, typing {st.typing}, private {st.privateDepth}, binding {f}.{i} of {st.env.size} frames, ty {clip ((bd.ty.map (·.pp)).getD (if bd.lazyTy.isSome then "(deferred)" else "none")) 120}, holds {clip bd.val.pp 120}")
  IO.println s!"lake exe sweep --readings{if priv then " (private copies too)" else ""}: {blocks.length} blocks, {rowsAll} rows, {states} states"
  for key in order.qsort (· < ·) do
    IO.println s!"  [{seen.getD ((key.splitOn "\n").head!) 0}] {key}"
  for (k, n) in mat.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    class/value/depth {k}: {n}"
  IO.println s!"sweep --readings: {order.size} distinct disagreements"
  return 0

end Sweep


namespace Sweep
open Ochr Ochr.Test Ochr.Surface Ochr.Registry

/-! ## `--typed` (lead76, docs/31 D391): what each machine function does to the OLD entries of the table of
unknowns' types (`TypedKeptG`), and whether a NEW unknown an old entry names at the end is referenced there -/

/-- The unknowns below `n` a value names. -/
def absesBelow (n : Nat) (v : Value) : List Nat := (List.range n).filter (v.hasAbs ·)

/-- The Bool mirror of `MState.Refd` (WF.lean): values of Ω, binding types, deferred types, the goal, the
generalisation and η records, closed under the types of referenced unknowns. NOT `refs` (not in `Refd`). -/
def refdSet (st : MState) : Array Bool := Id.run do
  let n := st.absTy.size
  let mut r := Array.replicate n false
  let mut work : Array Nat := #[]
  let mut base : List Value := (posVals st.env).map (·.2)
  for (_, _, b) in bindings st.env do
    if let some T := b.ty then base := T :: base
    if let some (P, ws, _) := b.lazyTy then base := P :: ws ++ base
  if let some G := st.goal then base := G :: base
  let mut direct : List Nat := []
  for (v, σ) in st.neutrals do direct := σ :: absesBelow n v ++ direct
  for (σ, v) in st.etaRefs do direct := σ :: absesBelow n v ++ direct
  for v in base do direct := absesBelow n v ++ direct
  for σ in direct do
    if σ < n && !r[σ]! then r := r.set! σ true; work := work.push σ
  let mut fuel := n * n + 10
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let σ := work.back!
    work := work.pop
    for τ in absesBelow n st.absTy[σ]! do
      if !r[τ]! then r := r.set! τ true; work := work.push τ
  r

/-- (i) the old entries changed, (ii) of those, the ones naming an unknown at or above the start's counter,
(iii) the new unknowns those name that the end state does not reference. -/
def oldEntries (A B : MState) : List Nat × List Nat × List Nat :=
  let n := A.absTy.size
  let ch := (List.range n).filter fun i => match A.absTy[i]?, B.absTy[i]? with
    | some x, some y => !x.exact y
    | _, _ => true
  let newOf (i : Nat) : List Nat := match B.absTy[i]? with
    | some T => ((List.range (B.absTy.size - n)).map (· + n)).filter (T.hasAbs ·)
    | none => []
  let ii := ch.filter fun i => !(newOf i).isEmpty
  if ii.isEmpty then (ch, [], []) else
  let rf := refdSet B
  let news := (ii.flatMap newOf).eraseDups
  (ch, ii, news.filter fun σ => !(rf[σ]?.getD false))

structure TStat where
  runs : Nat := 0
  ok : Nat := 0
  chRuns : Nat := 0
  chEntries : Nat := 0
  newRuns : Nat := 0
  unrefRuns : Nat := 0
  ex : Array String := #[]

instance : Inhabited TStat := ⟨{}⟩

def TStat.add (t : TStat) (A B : MState) (where_ : String) : TStat :=
  let (ch, ii, un) := oldEntries A B
  let t : TStat := { t with ok := t.ok + 1 }
  let t : TStat := { t with chEntries := t.chEntries + ch.length }
  let t : TStat := { t with chRuns := t.chRuns + (if ch.isEmpty then 0 else 1) }
  let t : TStat := { t with newRuns := t.newRuns + (if ii.isEmpty then 0 else 1) }
  let t : TStat := { t with unrefRuns := t.unrefRuns + (if un.isEmpty then 0 else 1) }
  if (!un.isEmpty || (!ii.isEmpty && t.ex.size < 4) || (!ch.isEmpty && t.ex.size < 2)) && t.ex.size < 12 then
    { t with ex := t.ex.push s!"{where_}: changed {ch}, naming new {ii}, unreferenced {un}; e.g. {ch.head?.map fun i => (A.absTy[i]!, B.absTy[i]!)}" }
  else t

def withFlight (st : MState) : Option (Value × Option Value) → MState
  | some (v, T) => { st with env := st.env.modify (st.env.size - 1) fun fr =>
      { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T } }
  | none => st

/-- merge1 (R8, D182): the sweep's rows asked a sealed program's OWN TYPING (`sealedType?`, the type-checking re-run,
deleted by D182); they now read the type D182 reads off its text (`sealedType`: the head's declared function type at its
arguments), in the old shape (`some T`; the read's failure is the run's). MERGE(D182): these rows' seam moved; they are
re-pointed, not rebuilt (VK01's sealed case, V09, V09b, HO02, the meanings' kinds). -/
def sealedTypeQ (fuel : Nat) (t : Term) : M (Option Value) := some <$> sealedType fuel t

/-! ### lead159: FT01, FT02 (reports): a FILL's type, read off the callee's domain or off its cell -/

mutual
/-- Every sealed program anywhere inside a value: its fields, its code, the texts nested in a text. -/
def ftSealedsV : Value → List Term
  | .succ w | .tRef w | .borrow _ w | .gloan _ w => ftSealedsV w
  | .tEq A a b => ftSealedsV A ++ ftSealedsV a ++ ftSealedsV b
  | .clo cs t rd | .tPi cs t rd => ftSealedsL cs ++ ftSealedsT t ++ ftSealedsRd rd
  | .sealed t => t :: ftSealedsT t
  | .ind _ _ _ ps fs => ftSealedsL ps ++ ftSealedsL fs
  | .tInd _ fs => ftSealedsL fs
  | _ => []
def ftSealedsL : List Value → List Term
  | [] => []
  | v :: vs => ftSealedsV v ++ ftSealedsL vs
def ftSealedsRd : List (DeclInfo × Value) → List Term
  | [] => []
  | (_, v) :: vs => ftSealedsV v ++ ftSealedsRd vs
def ftSealedsT : Term → List Term
  | .val v => ftSealedsV v
  | .assign _ t | .succ t | .ref t => ftSealedsT t
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => ftSealedsT t ++ ftSealedsT u
  | .matchNat _ z s => ftSealedsT z ++ ftSealedsT s
  | .pi _ ds c => ftSealedsTL ds ++ ftSealedsT c
  | .fix _ _ ds c _ b => ftSealedsTL ds ++ ftSealedsT c ++ ftSealedsT b
  | .call f as _ => ftSealedsT f ++ ftSealedsTL as
  | .eq a b c | .id a b c => ftSealedsT a ++ ftSealedsT b ++ ftSealedsT c
  | .ctor _ _ _ ps as => ftSealedsTL ps ++ ftSealedsTL as
  | .prim _ as | .tind _ as => ftSealedsTL as
  | .matchInd _ _ as => ftSealedsTA as
  | _ => []
def ftSealedsTL : List Term → List Term
  | [] => []
  | t :: ts => ftSealedsT t ++ ftSealedsTL ts
def ftSealedsTA : List (Hint × Term) → List Term
  | [] => []
  | (_, t) :: ts => ftSealedsT t ++ ftSealedsTA ts
end

/-- A sealed text's cells as [Close] writes them: each initial content with its ascription, if any. -/
def ftCells : Term → List (Value × Option Term)
  | .letIn _ (.ascribe (.val u) A) w => (u, some A) :: ftCells w
  | .letIn _ (.val u) w => (u, none) :: ftCells w
  | _ => []

/-- A fill's shape (`sealedType`'s two fill shapes): its call and the cell its final `peek` reads (outermost first). -/
def ftFill? (t : Term) : Option (Term × Nat) :=
  let m := t.closeCells.1.length
  match t.closeCells.2 with
  | .seq c (.prim "peek" [.place (.var v)]) => if v < m then some (c, m - 1 - v) else none
  | .letIn _ c (.seq (.assign (.deref (.var 0)) _) (.prim "peek" [.place (.var v)])) =>
    if v == 0 || v - 1 ≥ m then none else some (c, m - v)
  | _ => none

/-- The cell's own type, as the reference's `peek` reads it: its ascription, else its initial content's `valType?`. -/
def ftCellTy (fuel : Nat) (t : Term) (j : Nat) : M (Option Value) := do
  match (ftCells t)[j]? with
  | some (_, some (.val T)) => pure (some T)
  | some (_, some A) => some <$> evalType fuel A
  | some (u, none) => valType? fuel u
  | none => pure none

/-- The type the UNCHANGED checker read (before lead159): the content of the domain `&D` of the parameter the cell is
lent to, at the arguments (the old `fill` helper, copied). -/
def ftDomTy (fuel : Nat) (t : Term) : M (Option Value) := do
  let (us, _) := t.closeCells
  let m := us.length
  let some (.call (.val fv) as true, j) := ftFill? t | pure none
  let some P ← funType? fuel fv none | pure none
  let next := (← get).nextLoan
  let arg : Term → Option Value := fun
    | .val w => some w
    | .borrow (.var v) => if v < m then some (Value.borrow next us[m - 1 - v]!) else none
    | _ => none
  let some ws := as.mapM arg | pure none
  let some i := as.findIdx? (fun | .borrow (.var x) => x == m - 1 - j | _ => false) | pure none
  match (← paramTypes fuel P ws [i])[i]? with
  | some (some (.tRef D)) => pure (some D)
  | _ => pure none

/-- FT01/FT02's class of a read `R?` (`none`: the read failed) against the cell's own type `C?` at the state `st`. -/
def ftClass (cv : Value → Value → Bool) (R? C? : Option (Option Value)) : String :=
  match R?, C? with
  | _, none | _, some none => "the cell has no type of its own"
  | none, _ | some none, _ => "the read fails"
  | some (some R), some (some C) =>
    if R == C then "equal" else if cv R C then "different, convertible" else "different, NOT convertible"

def runT' {α : Type} (x : M α) (st : MState) : Option (α × MState) :=
  match runMachine x st 200000 with
  | (.ok a s, _, _) => some (a, s)
  | _ => none

def typedSweep (blocks : List (String × Block)) (deep : Bool) : IO UInt32 := do
  let cfg : Config := { recordStates := true, recordDeep := deep }
  let names := #["eval (recorded entry/exit pairs)", "dropValue (at each eval exit)", "nat access", "data access",
    "generalizeNeutral", "scrutType", "etaInPlace", "world start, Nat (refine)", "world start, data (ctorRefinement; refine)"]
  let mut st : Array TStat := names.map fun _ => {}
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    for row in r.rows do
      let w := s!"{bn}.{row.name}"
      -- eval pairs: an exit matches the latest open entry at the same location (depth 0) or depth (deep)
      let mut stack : Array (Loc × Nat × MState) := #[]
      let mut exits : Array (MState × Option (Value × Option Value)) := #[]
      let mut entries : Array MState := #[]
      let evs : Array (Bool × Bool × Loc × Option (Value × Option Value) × MState) := row.trace.filterMap fun
        | .state l e fl s => some (e, false, l, fl, s)
        | .deep e fl s => if deep then some (e, true, ⟨0, 0⟩, fl, s) else none
        | _ => none
      for (isExit, isDeep, l, fl, s) in evs do
        if !isExit then
          stack := stack.push (l, s.depth, s); entries := entries.push s
        else
          let idx := (List.range stack.size).reverse.find? fun i =>
            let (l', d, _) := stack[i]!
            if isDeep then d == s.depth && l'.start == 0 && l'.stop == 0 else l' == l && d == s.depth
          match idx with
          | some i =>
            let (_, _, a) := stack[i]!
            stack := stack.extract 0 i
            if fl.isSome then
              st := st.modify 0 fun t => ({ t with runs := t.runs + 1 }).add a (withFlight s fl) w
              exits := exits.push (s, fl)
          | none => pure ()
      -- dropValue at each exit
      for (s, fl) in exits do
        if let some (v, T) := fl then
          st := st.modify 1 fun t => { t with runs := t.runs + 1 }
          if let some (_, s') := runT' (dropValue 1000 v T) s then st := st.modify 1 fun t => t.add s s' w
      -- the place functions at each entry state, at every variable of the top frame
      for s in entries do
        if s.env.size == 0 then continue
        let nb := s.env[s.env.size - 1]!.binds.size
        for i in [0:nb] do
          let p := Place.var i
          let some (c, _) := runT' (content? p) s | continue
          let some c := c | continue
          let T? := (runT' (placeType? 1000 p) s).bind (·.1)
          st := st.modify 2 fun t => { t with runs := t.runs + 1 }
          if let some (_, s') := runT' (do natScrutinee 1000 p; accessPath 1000 p; accessNeutralHead 1000 p) s then
            st := st.modify 2 fun t => t.add s s' w
          if let some (.tInd ty _) := T? then
            st := st.modify 3 fun t => { t with runs := t.runs + 1 }
            if let some (_, s') := runT' (do abstractMatchCheck p ty; accessPath 1000 p; accessNeutralHead 1000 p) s then
              st := st.modify 3 fun t => t.add s s' w
            st := st.modify 5 fun t => { t with runs := t.runs + 1 }
            if let some (_, s') := runT' (scrutType 1000 p ty) s then st := st.modify 5 fun t => t.add s s' w
          match c with
          | .sealed _ =>
            st := st.modify 4 fun t => { t with runs := t.runs + 1 }
            if let some (_, s') := runT' (generalizeNeutral 1000 p c) s then st := st.modify 4 fun t => t.add s s' w
          | .abs σ =>
            match s.absTy[σ]? with
            | some .tNat =>
              st := st.modify 7 fun t => { t with runs := t.runs + 2 }
              if let some (_, s') := runT' (refine 1000 σ .zero) s then st := st.modify 7 fun t => t.add s s' w
              if let some (_, s') := runT' (do let σ' ← freshAbsR 1000 .tNat; refine 1000 σ (.succ (.abs σ'))) s then
                st := st.modify 7 fun t => t.add s s' w
            | some (.tInd n ps) =>
              let some (d, _) := runT' (lookupInd n) s | continue
              if d.ctors.length == 1 then
                st := st.modify 6 fun t => { t with runs := t.runs + 1 }
                if let some (_, s') := runT' (etaInPlace 1000 σ d ps) s then st := st.modify 6 fun t => t.add s s' w
              for k in [0:d.ctors.length] do
                st := st.modify 8 fun t => { t with runs := t.runs + 1 }
                if let some (_, s') := runT' (do let r ← ctorRefinement 1000 d ps k; refine 1000 σ r; pure r) s then
                  st := st.modify 8 fun t => t.add s s' w
            | _ => pure ()
          | _ => pure ()
  let mut bad := false
  for h : k in [0:names.size] do
    let t := st[k]!
    IO.println s!"{names[k]}: {t.runs} runs, {t.ok} successful; {t.chRuns} change an old entry ({t.chEntries} entries); {t.newRuns} put a NEW unknown into an old entry; {t.unrefRuns} leave such an unknown UNREFERENCED at the end"
    for x in t.ex do IO.println s!"    {x}"
    if t.unrefRuns > 0 then bad := true
  pure (if bad then 1 else 0)

end Sweep

namespace Sweep
open Ochr Ochr.Test Ochr.Surface Ochr.Registry

/-! ## `--evalat` (lead77): the CHECKER SIDE of the general statement (`Steps/Master.lean`'s `EvalAt`, `TailAt`), at
every recorded evaluation (`Config.recordEvals`: every call depth, private copies included, with the term, the run
flag, the hint and the given type). Each entry condition and each conjunct of the conclusion that reads the checker
alone is tested by a Bool mirror (quoted beside it); the semantic ones (`Rel`, `SGood`, `Asg`, `ValsP`, the reference's
run, `Ext`'s agreement, the meanings in `OutL`) are not runnable and are not tested here. -/

/-- `Term.hasHolePrim` (`Steps/StrictSim.lean`): a `hole` primitive anywhere in the term (not inside embedded values). -/
partial def hasHoleE : Term → Bool
  | .prim "hole" _ => true
  | .prim _ as | .tind _ as => as.any hasHoleE
  | .assign _ t | .succ t | .ref t => hasHoleE t
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => hasHoleE t || hasHoleE u
  | .matchNat _ z s => hasHoleE z || hasHoleE s
  | .pi _ ds c => ds.any hasHoleE || hasHoleE c
  | .fix _ _ ds c _ b => ds.any hasHoleE || hasHoleE c || hasHoleE b
  | .call f as _ => hasHoleE f || as.any hasHoleE
  | .eq a b c | .id a b c => hasHoleE a || hasHoleE b || hasHoleE c
  | .ctor _ _ _ ps as => ps.any hasHoleE || as.any hasHoleE
  | .matchInd _ _ arms => arms.any (hasHoleE ·.2)
  | _ => false

/-- `DecideScope.topReadings`: the top frame's readings, innermost first. -/
def topReadingsE (st : MState) : List DeclInfo :=
  ((st.env.back?.map (·.binds.toList.map (·.decl))).getD []).reverse

/-- `scopeState` (`DecisionsInst`): the state's tables with one frame whose bindings carry the readings `sc`. -/
def scopeStateE (st : MState) (sc : List DeclInfo) : MState :=
  { st with env := #[{ binds := (sc.reverse.map fun d =>
      ({ hint := ⟨"_"⟩, ty := none, val := .bot, decl := d } : Binding)).toArray }] }

/-- `declIndsOk` (`TableFacts`, lead81): every inductive a reading names passes `ok`. -/
partial def declIndsOkE (ok : String → Bool) : DeclInfo → Bool
  | .ind n args => ok n && args.all (declIndsOkE ok)
  | .pi c | .ref c => declIndsOkE ok c
  | .alt ds => ds.all (declIndsOkE ok)
  | _ => true

/-- `ScopeDeclared st (topReadings st)` (`TableFacts`, lead81): the readings that do not name a declared inductive. -/
def scopeUndeclE (st : MState) : List DeclInfo :=
  (topReadingsE st).filter fun d => !declIndsOkE (fun m => st.inds.any (·.name == m)) d

/-- `ValClean n v` (`CleanDefs`): unknowns below `n`, and `RefOk` (no misplaced `&`, no loan or mark at a
`&`-sensitive position or a recorded type). -/
def valCleanE (n : Nat) (v : Value) : Bool := !absAbove n v && !refMisplaced v && !loanMisplacedS v
/-- `TyClean n T`: clean, and no loan or mark anywhere (`Value.hasLoan` reads `.loan` and `.gloan`). -/
def tyCleanE (n : Nat) (T : Value) : Bool := valCleanE n T && !T.anyAtom isLoanAtom && !T.hasBorrow
def optTyCleanE (n : Nat) : Option Value → Bool | some T => tyCleanE n T | none => true
/-- `Value.KindOf`'s mirror: a borrow held at a stored type is held at a borrow type (lead87). -/
def kindOkE : Value → Option Value → Bool
  | .borrow .., some T => (T matches .tRef _)
  | _, _ => true

/-- mc7 (RULING-mc7-4, the third whole-checker fact's row, (H0)): the frames present at entry whose number of temporaries
differs at exit (`f: entry→exit`), and a frame missing at exit. -/
def tempsCountViols (a b : MState) : List String := Id.run do
  let mut out : List String := []
  for h : f in [0:a.env.size] do
    match b.env[f]? with
    | none => out := out ++ [s!"frame {f} gone"]
    | some fb => if fb.temps.size != a.env[f].temps.size then out := out ++ [s!"frame {f}: {a.env[f].temps.size}→{fb.temps.size}"]
  out

/-- lead87 (TM, RULING-87-6 (a)): the twelfth change's runnable half: each temporary of the entry holding no label (no
borrow at its top) is at the exit at the same frame and index and holds no label. Classed: the frame gone (by the
frame's depth from the top of the entry: `top`, `top-1`, …), the index gone, a label appeared. -/
def tmViols (a b : MState) : List String := Id.run do
  let mut out : List String := []
  let isB : Value → Bool := fun | .borrow .. => true | _ => false
  for h : f in [0:a.env.size] do
    let fa := a.env[f]
    let d := a.env.size - 1 - f
    let fl := if d == 0 then "top" else s!"top-{d}"
    for hi : i in [0:fa.temps.size] do
      let w := fa.temps[i]
      if !isB w then
        match b.env[f]? with
        | none => out := out ++ [s!"frame gone ({fl})"]
        | some fb => match fb.temps[i]? with
          | none => out := out ++ [s!"index gone ({fl}, {i} of {fa.temps.size}→{fb.temps.size})"]
          | some w' => if isB w' then out := out ++ [s!"label appeared ({fl})"]
  out.eraseDups

/-- lead88 (RULING-88-1, -2, -3): the twelfth change's clause in its two-case form (`TempKept`), runnable half, at the
temporaries of the entry: (positions) each temporary holding a label is at the exit at the same frame and index;
(labels) it holds the SAME label (a), or, at a POSITIVE private depth only, it is `⊥` (b: its borrow ended inside a
copy, where D106's refusal is off); (⊥) a `⊥` temporary is `⊥` at the exit; (rewritten) a label-holder's content
differs syntactically; the count of label-holders; and the case-(b) instances. Classed as `tmViols`. -/
def tlScan (a b : MState) : List String × List String × List String × Nat × List String := Id.run do
  let mut pos : List String := []
  let mut lab : List String := []
  let mut rw : List String := []
  let mut bc : List String := []
  let mut n := 0
  let pd := s!"pd {a.privateDepth}→{b.privateDepth}"
  for h : f in [0:a.env.size] do
    let fa := a.env[f]
    let d := a.env.size - 1 - f
    let fl := if d == 0 then "top" else s!"top-{d}"
    for hi : i in [0:fa.temps.size] do
      let w := fa.temps[i]
      let w'? := (b.env[f]?).bind (·.temps[i]?)
      if w == .bot then
        match w'? with
        | some .bot => pure ()
        | some w' => lab := lab ++ [s!"⊥ not kept: {clip w'.pp 30} ({fl}; {pd})"]
        | none => pure ()
      if let .borrow l _ := w then
        n := n + 1
        match b.env[f]? with
        | none => pos := pos ++ [s!"frame gone ({fl}; {pd})"]
        | some fb => match fb.temps[i]? with
          | none => pos := pos ++ [s!"index gone ({fl}, {i} of {fa.temps.size}→{fb.temps.size}; {pd})"]
          | some w' =>
            match w' with
            | .borrow l' _ => if l' != l then lab := lab ++ [s!"label changed ({fl}; {pd})"]
            | .bot => if a.privateDepth > 0 then bc := bc ++ [s!"ended ({fl}; {pd})"]
                      else lab := lab ++ [s!"label lost to ⊥ at depth 0 ({fl}; {pd})"]
            | _ => lab := lab ++ [s!"label lost to {clip w'.pp 30} ({fl}; {pd})"]
            if w' != w then rw := rw ++ [s!"{clip w.pp 60} ↦ {clip w'.pp 60} ({pd})"]
  (pos.eraseDups, lab.eraseDups, rw, n, bc.eraseDups)

/-- mc7 ((L0)): the temporaries present at entry holding no loan and no mark that hold one at exit (where they remain). -/
def tempsLoanViols (a b : MState) : List String := Id.run do
  let mut out : List String := []
  for h : f in [0:a.env.size] do
    if let some fb := b.env[f]? then
      let ta := a.env[f].temps
      for h2 : i in [0:ta.size] do
        if let some vb := fb.temps[i]? then
          if !ta[i].hasLoanOrMark && vb.hasLoanOrMark then
            out := out ++ [s!"frame {f} temp {i}: {clip ta[i].pp 60} → {clip vb.pp 80}"]
  out

/-- The profile (`Temps.prof`). -/
def profS (s : MState) : List Nat := s.env.toList.map (·.temps.size)

/-- lead89 (RULING-89-1): `KeptOrEnded x F`'s runnable form across one run of a quiet operation, from `a` to `b`:
every temporary of `a` below the floor `F` that holds no loan, no mark and no borrow below its root (the premises) is at
`b` at the same frame and index and is the SAME value, or held a borrow and is `⊥`. Returns (the violations, every
rewrite seen below the floor whatever the premises (a report: the class where a refinement or a re-run fires on the
main Ω inside a quiet operation), the number of temporaries meeting the premises). -/
def korScan (F : List Nat) (a b : MState) : List String × List String × Nat := Id.run do
  let mut bad : List String := []
  let mut rw : List String := []
  let mut n := 0
  let pd := s!"pd {a.privateDepth}"
  for h : f in [0:a.env.size] do
    let fa := a.env[f]
    let d := a.env.size - 1 - f
    let fl := if d == 0 then "top" else s!"top-{d}"
    for hi : i in [0:fa.temps.size] do
      if i < F.getD f 0 then
        let w := fa.temps[i]
        let prem := !w.anyAtom isLoanAtom && !w.borrowBelowRoot
        let w'? := (b.env[f]?).bind (·.temps[i]?)
        let ok := match w'? with
          | some w' => w' == w || ((w matches .borrow ..) && w' == .bot)
          | none => false
        if prem then
          n := n + 1
          if !ok then
            bad := bad ++ [s!"{fl}#{i}: {clip w.pp 50} ↦ {(w'?.map (clip ·.pp 50)).getD "GONE"} ({pd})"]
        if let some w' := w'? then
          if w' != w && !((w matches .borrow ..) && w' == .bot) then
            rw := rw ++ [s!"{if prem then "" else "[outside the premises] "}{fl}#{i}: {clip w.pp 50} ↦ {clip w'.pp 50} ({pd})"]
  (bad, rw, n)

/-- `StClean st` (`CleanDefs`), clause by clause: the failing clauses' names. Read through `env.erase`, which drops
only the temporaries' stored types, so the frames' temporaries and bindings are read as they are. -/
def stCleanViols (st : MState) : List String := Id.run do
  let n := st.absTy.size
  let mut out : List String := []
  for fr in st.env.toList do
    -- mc13 (design (α)): Ω's values, and a deferred type's arguments, with the root clause (StClean's mirror)
    if fr.temps.any (fun v => !valCleanE n v || v.borrowBelowRoot) then out := "a temporary" :: out
    for b in fr.binds.toList do
      if !valCleanE n b.val || b.val.borrowBelowRoot then out := "a binding's value" :: out
      if let some T := b.ty then if !tyCleanE n T then out := "a binding's stored type" :: out
      if let some (P, ws, _) := b.lazyTy then
        if !tyCleanE n P || ws.any (fun w => !valCleanE n w || w.borrowBelowRoot) then out := "a deferred type" :: out
  if st.absTy.any (!tyCleanE n ·) then out := "an unknown's type" :: out
  if let some G := st.goal then if !tyCleanE n G then out := "the goal" :: out
  if st.refs.any (fun (σ, r) => σ ≥ n || !tyCleanE n r) then out := "a refinement" :: out
  if st.etaRefs.any (fun (σ, r) => σ ≥ n || !tyCleanE n r) then out := "an η record" :: out
  if st.neutrals.any (fun (m, σ) => σ ≥ n || !tyCleanE n m) then out := "a generalisation record" :: out
  if st.globals.any (fun g => !tyCleanE n g.ty || !valCleanE n g.val || g.val.borrowBelowRoot || g.absTys.any fun (σ, T) => σ ≥ n || !tyCleanE n T) then
    out := "a global" :: out
  if st.absTy.size != st.nextAbs then out := "CounterAligned" :: out
  -- mc10 (RULING-mc10-4): the [Rec] stack's functions and entries (`recHead` returns a function as a call's head)
  if st.recStack.any (fun r => !valCleanE n r.fn || r.fn.hasBorrow || r.entries.any fun o => o.any (· ≥ n)) then
    out := "a [Rec] entry" :: out
  out.eraseDups

/-- mc11 (RULING-mc11-3 (3)): the candidate clauses of D111 as an invariant of "clean", MIRROR ONLY (not yet in
`StClean`): one name per clause, at the state `st` and the evaluated term `t`. -/
def d111Viols (st : MState) (t : Term) : List String := Id.run do
  let mut out : List String := []
  let bbr (v : Value) : Bool := v.borrowBelowRoot
  let ty (T : Value) : Bool := T.hasBorrow
  for fr in st.env.toList do
    if fr.temps.any bbr || fr.binds.any (bbr ·.val) then out := "a borrow below a root in Ω" :: out
    for b in fr.binds.toList do
      if let some T := b.ty then if ty T then out := "a borrow value in a type" :: out
      if let some (P, ws, _) := b.lazyTy then
        if ty P then out := "a borrow value in a type" :: out
        if ws.any bbr then out := "a borrow below a root in Ω" :: out
  if (termCodeVals t).any bbr then out := "a borrow below a root in an embedded value" :: out
  if st.globals.any (fun g => bbr g.val || (g.fn?.any fun f => (termCodeVals f).any bbr)) then
    out := "a borrow below a root in a global" :: out
  if st.globals.any (fun g => ty g.ty) || st.absTy.any ty || st.goal.any ty then out := "a borrow value in a type" :: out
  if st.refs.any (ty ·.2) || st.etaRefs.any (ty ·.2) || st.neutrals.any (ty ·.1) then
    out := "a borrow in a record" :: out
  out.eraseDups

/-- `Term.EmbTyped`'s decidable shadow: every unknown of `Term.AbsReach st t` (the term's unknowns, closed under the
unknowns their table types name) is below the counter. Lists `n` for an embedded value naming an unknown at or above the
counter `n`, and `σ` for a reached unknown whose table type names one. -/
def absReachAbove (st : MState) (t : Term) : List Nat := Id.run do
  let n := st.absTy.size
  let mut seen : Array Bool := Array.replicate n false
  let mut work : Array Nat := #[]
  let mut above : List Nat := []
  for w in termCodeVals t do
    if absAbove n w then above := n :: above
    for σ in absesBelow n w do
      if !seen[σ]! then seen := seen.set! σ true; work := work.push σ
  let mut fuel := n * n + 10
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let σ := work.back!
    work := work.pop
    let T := st.absTy[σ]!
    if absAbove n T then above := σ :: above
    for τ in absesBelow n T do
      if !seen[τ]! then seen := seen.set! τ true; work := work.push τ
  above.eraseDups

/-- A condition's tally: runs tested, violations, the first three examples, the violations by class of run. -/
structure CStat where
  tested : Nat := 0
  viol : Nat := 0
  ex : Array String := #[]
  byClass : Array (String × Nat) := #[]
  /-- the first example of each class -/
  clsEx : Array (String × String) := #[]
  /-- violations at GATED runs: in the plain mode, successful, outside private copies or in one whose first run is
  unchecked (a sealed re-run, a stuck scrutinee's) -/
  gviol : Nat := 0
deriving Inhabited

def bumpC (cls : Array (String × Nat)) (k : String) : Array (String × Nat) :=
  match cls.findIdx? (·.1 == k) with
  | some i => cls.modify i fun (a, b) => (a, b + 1)
  | none => cls.push (k, 1)

def former : Term → String
  | .place _ => "place" | .borrow _ => "borrow" | .assign .. => "assign" | .letIn .. => "let" | .seq .. => "seq"
  | .matchNat .. => "matchNat" | .const _ => "const" | .val _ => "val" | .sort _ => "sort" | .pi .. => "pi"
  | .fix .. => "fix" | .call .. => "call" | .nat => "Nat" | .zero => "Z" | .succ _ => "S" | .unit => "Unit"
  | .tt => "tt" | .eq .. => "Eq" | .cong .. => "cong" | .ref _ => "&A" | .id .. => "Id" | .ascribe .. => "ascribe"
  | .prim n _ => s!"prim {n}" | .tind .. => "tind" | .ctor .. => "ctor" | .matchInd .. => "matchInd"

def ownStr : Option Bool → String
  | some true => "checked" | some false => "unchecked" | none => "tail"

/-- lead140: the checker-side shape test mirroring `Strict.BlockHeadV` (Meaning/Strict/VOkDef.lean): a closure of no
captures whose code is a `fix` with the codomain `uncheckedBlockType` (or `&` of it: `Term.refBody`) or an embedded
`.val B`. -/
def isBlockHeadV : Value → Bool
  | .clo [] (.fix _ _ _ c _ _) _ => match c with
    | .prim "uncheckedBlockType" [] => true
    | .ref (.prim "uncheckedBlockType" []) => true
    | .val _ => true
    | _ => false
  | _ => false

/-- lead170 (the orchestrator's ruling (4)): the mirror of `Strict.BlockPi` (Strict/VOkDef.lean), an untyped block's
function type `Π(…). uncheckedBlockType` (or `&uncheckedBlockType`): `isBlockHeadV`'s shape WITHOUT its third case
(a codomain `.val B`, a typed block's type, which the checker reads and TS01 tests). -/
def isBlockPiS : Value → Bool
  | .tPi [] (.pi _ _ c) _ => match c with
    | .prim "uncheckedBlockType" [] => true
    | .ref (.prim "uncheckedBlockType" []) => true
    | _ => false
  | _ => false

/-- What `.val w` embeds (the census for `StepVal`), with the type the run returned where it succeeded. -/
def valKind (w : Value) (T? : Option (Option Value)) : String :=
  match w with
  | .abs _ => "an unknown" | .clo .. => "a closure" | .gfn _ => "a global function"
  | .sealed _ => match T? with
    | some (some (.tPi ..)) => "a sealed program of Π type" | some (some _) => "a sealed program, other type"
    | some none => "a sealed program, no type returned" | none => "a sealed program (run failed)"
  | .ind .. => "a constructor value" | .bot => "⊥" | .proof => "⋆ (a proof token)"
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => "a type"
  | .zero | .succ _ => "a number" | .unit => "()" | .borrow .. => "a borrow" | .loan _ => "a loan" | .gloan .. => "a mark"

/-- An open entry: the term, its flag, hint and given type, the state at entry, and its caller. -/
structure OpenE where
  t : Term
  own : Option Bool
  hg : Option Value × Option Value
  st : MState
  caller : String
  /-- for a run inside a private copy: the last public run around it and the first run inside the copy -/
  chain : String := ""
  /-- inside a private copy: the run flag of the first run inside it (`some false`: an unchecked re-run at a fresh
  start, a sealed re-run or a stuck scrutinee's; `some true`: a type computation's typed run) -/
  firstPrivOwn : Option Bool := none
  /-- an evaluation of a tail check's own term, directly under it (`checkTailAt`'s `eval t; k v T`): the tail check's
  entry state; this evaluation's exit is the LEAF where the continuation runs -/
  tailEntry : Option MState := none
  /-- lead79: this run's number in its row's trace, and its parent's (the open run around it when it started): the
  seams between a run and its sub-runs (`seamPass`) -/
  id : Nat := 0
  par : Option Nat := none
deriving Inhabited

def recEq (a b : RecCtx) : Bool :=
  a.fn == b.fn && a.entries == b.entries && a.cands == b.cands && a.uid == b.uid  -- merge1 (R8, D182): `RecCtx.tests` deleted with the typing re-run

def modeR (st : MState) : Bool := !st.headEval && !st.copying && !st.inPlace

/-- `Form.Inv`'s mirrors, by its conjuncts (`Steps/Form.lean`: WF1 WF2 WF3 WF4 WF6 WF8 WF10 WF11 WF12 WF14 WF15 WF16,
`ShapeFacts` = fits (U, V, R, P), loans (L′), ctors (N), proofCopy (C⋆), etaHint (Hη), etaNoSelf (Hη≠), readingsSorted
(Rd); the loans' bound is in (WF6)'s mirror; `KindTyped` (K)). Not the candidates, the reports, (WF9) or (D104)/(D106),
which are not conjuncts of `Inv`. -/
def invClauses : List Clause :=
  [wf1, wf2, wf3, wf4, wf6, wf8, wf10, wf11, wf12, noopClause, readingsLoanFree, hintFreeSealed, shapeFacts,
   loansLiveL', ctorsData, proofCopy, etaHintFree, etaNoSelf, readingsSorted, proofBindsC, kindTyped]

/-- A mirror's violation that is one of `Inv`'s: not the mirrors' report-only kinds (`(not the clause…)`), and of
`shapeFacts` only (V) (`ShapeFacts.fits`; (U), (R), (P) went with main's D94). -/
def invKind (c : Clause) (v : Viol) : Bool :=
  !v.kind.startsWith "(not the clause" && (c.name != shapeFacts.name || v.kind.startsWith "(V)")

/-- `MState.norm` (`Steps/Form.lean`): the kernel `Pre` reads; every other field at its default. -/
def normE (st : MState) : MState :=
  { env := st.env.map (fun fr => { fr with tempTys := #[] }), globals := st.globals, inds := st.inds,
    nextLoan := st.nextLoan, nextAbs := st.nextAbs, absTy := st.absTy, absDecl := st.absDecl, refs := st.refs,
    etaRefs := st.etaRefs, goal := st.goal, neutrals := st.neutrals, liveScope := st.liveScope }

def noteC (tab : Std.HashMap String CStat) (k : String) (bad : Bool) (cls w ex : String) : Std.HashMap String CStat :=
  let c := tab.getD k {}
  let c := { c with tested := c.tested + 1 }
  let c := if !bad then c else
    { c with viol := c.viol + 1, byClass := bumpC c.byClass cls,
             gviol := c.gviol + (if cls.endsWith " | GATED" then 1 else 0),
             ex := if c.ex.size < 3 && !c.ex.any (·.startsWith (w ++ ":")) then c.ex.push ex else c.ex,
             clsEx := if c.clsEx.any (·.1 == cls) then c.clsEx else c.clsEx.push (cls, ex) }
  tab.insert k c

/-- lead89 (RULING-89-1): the `KeptOrEnded` row of one quiet operation across one run `a` → `b` at the floor `F` (tested
where a temporary meets the premises), and the report of every rewrite seen below the floor. -/
def korNote (tab : Std.HashMap String CStat) (id op : String) (F : List Nat) (a b : MState) (cls w ex : String) :
    Std.HashMap String CStat :=
  let (kb, kr, kn) := korScan F a b
  let tab := if kn > 0 then noteC tab s!"{id} KeptOrEnded {op}" (!kb.isEmpty) cls w s!"{ex}: {kb.take 2}" else tab
  noteC tab s!"KOr (report) a rewrite of a waiting temporary inside a quiet operation | {op}" (!kr.isEmpty) cls w
    s!"{ex}: {kr.take 2}"

/-- lead89: `endBorrowArgs n` from the call point (the last argument `v` pushed on `ps`), at the floor `subTop (n+1)`. -/
def korArgs (tab : Std.HashMap String CStat) (n : Nat) (ps : MState) (v : Value) (T : Option Value) (cls w ex : String) :
    Std.HashMap String CStat :=
  match runT' (pushTemp v T "evalCall") ps with
  | none => tab
  | some (_, s1) =>
    let topN := ((s1.env[s1.env.size - 1]?).map (·.temps.size)).getD 0
    if topN < n + 1 then tab else
    match runT' (endBorrowArgs 1000 n) s1 with
    | none => tab
    | some (_, s2) =>
      let P := profS s1
      korNote tab "KO10" "endBorrowArgs (subTop (n+1))" (P.modify (P.length - 1) (· - (n + 1))) s1 s2 cls w ex

/-- lead90 (RULING-90-1 (2)): the rename's premise `LabelsOwned F st` (`TempsUniform.lean`), its violations: a vouched
temporary below the floor holding a label at or above the counter, or not that label's one holder in Ω. -/
def labelsOwnedViols (F : List Nat) (st : MState) : List String :=
  let holders (l : Nat) : Nat := ((posVals st.env).filter fun (_, v) => match v with
    | .borrow m _ => m == l | _ => false).length
  (List.range st.env.size).flatMap fun f => match (st.env[f]? : Option Frame) with
    | some fr => (List.range (min (F.getD f 0) fr.temps.size)).filterMap fun i => match (fr.temps[i]? : Option Value) with
      | some (Value.borrow l u) =>
        let w := Value.borrow l u
        if !w.anyAtom isLoanAtom && !w.borrowBelowRoot && (l ≥ st.nextLoan || holders l != 1) then
          some s!"#{f}.{i} ℓ{l} (counter {st.nextLoan}, holders {holders l})" else none
      | _ => none
    | none => []

/-- lead90 (job 1; RULING-90-1): the call family's checker-form rows, from the call point (the last argument `v` pushed on
`ps`), at the floor `subTop (n+1)`: KO11 `closeCall n` FORCED at every call point at both kinds (a datum; a borrow result:
`QuietCloseCallG`; the closed-off branch of an accepted global, `CallEnterG`'s, is `closeCall` from the call point after
the stuck body's run is discarded); KO12 the whole call phase (`callFn`, untyped) where it closes off at once, a head
under check (`CallUnderCheckG`'s checker clause), tested where the rename's premise holds; KOp (report) where the premise
fails (expected never); KO13 [Lend]'s marks and the end of an argument's label (`lendEnv .mark`/`.ended`, the whole
profile: `QuietLendMarkG`, `QuietLendEndedG`). -/
def korClose (tab : Std.HashMap String CStat) (n : Nat) (ps : MState) (v : Value) (T : Option Value) (cls w ex : String) :
    Std.HashMap String CStat := Id.run do
  let mut tab := tab
  let some (_, s1) := runT' (pushTemp v T "evalCall") ps | return tab
  let topN := ((s1.env[s1.env.size - 1]?).map (·.temps.size)).getD 0
  if topN < n + 1 then return tab
  let P := profS s1
  let F := P.modify (P.length - 1) (· - (n + 1))
  for k in [Kind.data, Kind.ref] do
    if let some (_, s2) := runT' (closeCall 1000 n k) s1 then
      tab := korNote tab "KO11" s!"closeCall, {if k == .ref then "a borrow result" else "a datum"} (subTop (n+1))" F s1 s2 cls w ex
  let lv := labelsOwnedViols F s1
  tab := noteC tab "KOp (report) the rename's premise fails at a call point (LabelsOwned below the call's own)"
    (!lv.isEmpty) cls w s!"{ex}: {lv.take 2}"
  let f0 := s1.env.size - 1
  if lv.isEmpty then
    if let some (true, _) := runT' (do let (fv, _) ← callTemps f0 n; underCheck fv) s1 then
      if let some (_, s2) := runT' (callFn 1000 false none n #[] false) s1 then
        tab := korNote tab "KO12" "callFn closing off at once, a head under check (subTop (n+1))" F s1 s2 cls w ex
  if let some ((_, ws), _) := runT' (callTemps f0 n) s1 then
    for u in ws do
      if let .borrow l _ := u then
        if let some (_, s2) := runT' (lendEnv 1000 (.mark l s1.nextLoan)) s1 then
          tab := korNote tab "KO13" "lendEnv .mark (whole profile)" P s1 s2 cls w ex
        if let some (_, s2) := runT' (lendEnv 1000 (.ended l [])) s1 then
          tab := korNote tab "KO13" "lendEnv .ended (whole profile)" P s1 s2 cls w ex
  return tab

/-- lead147 (the reference undefined at the bound, lead146's report §3, recommendation C3): two reports at the CALL POINT
(the last argument `v` pushed on `ps`) of a call whose head term is `f` and whose callee value (`callTemps`, after
`recHead`) is the function under check (`underCheck`: its frame on the [Rec] stack). UH01: by run kind (`own`, the
`typed` flag `evalCall` hands `callFn`) and by the HEAD TERM'S FORM: an embedded value `.val (.gfn g)`, a place, a named
constant, anything else (the design identifies the callee by the syntax `.val (.gfn cur)`; `UcCurHeadG`'s row). UR01: at
a run that is NOT type-checking (where `callFn` does not run [Rec]), [Rec]'s own test (`recCheck fv ws`) run anyway on
the call point's state: FAIL where it would reject (D205's principle 10: every untyped call of the function under check
is at a call site a typed check tested), split by whether the call record exits successfully (`ok`). -/
def uhRows (tab : Std.HashMap String CStat) (f : Term) (n : Nat) (ps : MState) (v : Value) (T : Option Value)
    (own : Option Bool) (ok : Bool) (cls w ex : String) : Std.HashMap String CStat := Id.run do
  let mut tab := tab
  let some (_, s1) := runT' (pushTemp v T "evalCall") ps | return tab
  let topN := ((s1.env[s1.env.size - 1]?).map (·.temps.size)).getD 0
  if topN < n + 1 then return tab
  let some ((fv, ws), _) := runT' (callTemps (s1.env.size - 1) n) s1 | return tab
  let some (true, _) := runT' (underCheck fv) s1 | return tab
  let typed := own == some true
  let kindS := if typed then "type-checking" else "not type-checking"
  let form : String := match f with
    | .val (.gfn g) => if Value.gfn g == fv then "an embedded value .val (.gfn cur)" else "an embedded value of another global"
    | .val _ => "an embedded value, not a global"
    | .place (.var _) => "a place (a variable)"
    | .place _ => "a place (a path)"
    | .const _ => "a named constant"
    | _ => "anything else"
  tab := noteC tab s!"UH01 (report) a call of the function under check | {kindS} | head: {form}" true cls w
    s!"{ex}; head {clip (f.pp []) 60}, callee {fv.pp}, args {clip (", ".intercalate (ws.toList.map (·.pp))) 120}"
  if !typed then
    let pass := (runT' (recCheck fv ws none) s1).isSome
    let detail : List String := s1.recStack.flatMap fun ctx =>
      if ctx.fn != fv then [] else ctx.cands.map fun j =>
        let entry := match ctx.entries[j]?.join with
          | some σ => ((runT' (expandRefs s1.refs (.abs σ)) s1).map (·.1.pp)).getD "(expandRefs failed)"
          | none => "(no entry)"
        s!"position {j}: argument {(ws[j]?.map (·.pp)).getD "(none)"}, entry as refined {clip entry 120}"
    tab := noteC tab s!"UR01 (report) [Rec]'s test at a call of the function under check, run not type-checking: FAIL | the call exits {ok}"
      (!pass) cls w s!"{ex}; head {clip (f.pp []) 60}; {detail.take 2}"
  return tab

/-- The decision procedure's reading of `t` at `st` (`DecTab.declOf` at the top frame's scope). -/
def declOfAt (st : MState) (t : Term) : Option DeclInfo := (runT' (withLive true (declOf 1000 false [] [] t)) st).map (·.1)

/-- The values at every place of every frame, through constructor fields, borrows' contents and marks (`placesIn`'s
walk, every root of Ω). -/
def allPlaceVals (st : MState) : List Value :=
  (posVals st.env).flatMap fun (_, v) => (placesIn (.var 0) v 12).map (·.2)

/-- `MovedPlace.sealed_loanFree`'s conclusion at a state: every sealed program at a place whose fills are none
(`fillHoles = []`) holds no loan and no mark (`hasLoan`). The offending programs, with the labels' liveness. -/
def sealedFreeViols (st : MState) : List String :=
  (allPlaceVals st).filterMap fun v => match v with
    | .sealed _ =>
      if (fillHoles st.env v).isEmpty && v.anyAtom isLoanAtom then
        let ls := v.loans
        some s!"{clip v.pp 160} [labels {ls}, live {ls.filter (liveLoan st.env)}, loans {v.anyAtom fun | .loan _ => true | _ => false}, marks {v.anyAtom fun | .gloan .. => true | _ => false}]"
      else none
    | _ => none

/-- `Term.valsOk`'s positions (`Strict/Comb.lean`: the term's own `.val`s, not inside values' code), each with the
term former and position it sits directly under. -/
partial def valsUnder (parent : String) : Term → List (Value × String)
  | .val v => [(v, parent)]
  | .assign _ t => valsUnder "assign" t
  | .succ t => valsUnder "S" t
  | .ref t => valsUnder "&A" t
  | .letIn _ t u => valsUnder "let (bound)" t ++ valsUnder "let (body)" u
  | .seq t u => valsUnder "; (first)" t ++ valsUnder "; (second)" u
  | .cong t u => valsUnder "cong" t ++ valsUnder "cong" u
  | .ascribe t u => valsUnder "ascribe (term)" t ++ valsUnder "ascribe (type)" u
  | .matchNat _ z s => valsUnder "matchNat (arm)" z ++ valsUnder "matchNat (arm)" s
  | .pi _ ds c => ds.flatMap (valsUnder "pi (domain)") ++ valsUnder "pi (codomain)" c
  | .fix _ _ ds c _ b => ds.flatMap (valsUnder "fix (domain)") ++ valsUnder "fix (codomain)" c ++ valsUnder "fix (body)" b
  | .call f as _ => valsUnder "call (head)" f ++ as.flatMap (valsUnder "call (argument)")
  | .eq a b c => [a, b, c].flatMap (valsUnder "Eq")
  | .id a b c => [a, b, c].flatMap (valsUnder "Id")
  | .prim n as => as.flatMap (valsUnder s!"prim {n}")
  | .tind _ as => as.flatMap (valsUnder "tind (argument)")
  | .ctor _ _ _ ps as => ps.flatMap (valsUnder "ctor (parameter)") ++ as.flatMap (valsUnder "ctor (field)")
  | .matchInd _ _ arms => arms.flatMap fun (_, t) => valsUnder "matchInd (arm)" t
  | _ => []

/-- A type value (the model's `Value.isTyVal`). -/
def _root_.Ochr.Value.isTyValS : Value → Bool
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => true
  | _ => false

/-- `ValsP`'s shadow at one embedded value (RULING-77-T1; restated by lead78 after the model's eleventh change, docs/31
D396). The reference now TESTS a value it types by the hint (`⋆`, a type value, a sealed program): `ValsP` there is a
theorem (`Strict.valsP_of_hintTested`); a constructor value is strict already. What `ValsP` can still refuse whatever
the state: a label (a borrow, a loan, a mark: `EmbOk` refuses them too), and `S` of a value that cannot mean a number
(not a number, an unknown or a sealed program). The rest (an unknown, a closure, a global) it refuses only by a
semantic fact the sweep cannot test. The kind, or none. -/
def valsPRefused (_st : MState) : Value → Option String
  | .borrow .. | .loan _ | .gloan .. => some "a label"
  | .succ w => match w with
    | .zero | .succ _ | .abs _ | .sealed _ => none
    | _ => some "S of a value that cannot mean a number"
  | _ => none

/-! ### lead78, task 1 (a): the viability of a strict `.val` at a hint-typed value (reports) -/

/-- A value the reference types by the hint (`RunCongr.valT`'s fall-through), syntactically: a type value, `⋆`, a sealed
program (Π or not: undecidable here), a label. Under the proposal its `.val` TESTS the hint, so its tail reads it. -/
def hintTypedV : Value → Bool
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. | .proof | .sealed _ => true
  | _ => false

/-- The reference's hint at a position (`Run.lean`'s clauses): none (`err`), or a type the term names. -/
inductive HintC | err | ty (T : Term) | outer
deriving Inhabited

def HintC.str : HintC → String
  | .err => "err" | .ty _ => "a type" | .outer => "the run's hint"

/-- Every embedded value of `t` with the reference's hint at it (tails out of tail position at `err`, as `runT false`). -/
partial def valsHinted (h : HintC) (tl : Bool) : Term → List (Value × HintC × String)
  | .val v => [(v, h, "")]
  | .assign _ t => (valsHinted (.ty .unit) false t).map fun (v, _, p) => (v, .ty .unit, s!"assign{p}")
  | .succ t => (valsHinted (.ty .nat) false t).map fun (v, h, p) => (v, h, s!"S{p}")
  | .letIn _ t u => (valsHinted .err false t).map (fun (v, h, p) => (v, h, s!"let (bound){p}")) ++
      valsHinted (if tl then h else .err) tl u
  | .seq t u => (valsHinted .err false t).map (fun (v, h, p) => (v, h, s!"; (first){p}")) ++
      valsHinted (if tl then h else .err) tl u
  | .ascribe t A => (valsHinted (.ty A) false t).map (fun (v, h, p) => (v, h, s!"ascribe (term){p}")) ++
      (valsHinted .err false A).map (fun (v, h, p) => (v, h, s!"ascribe (type){p}"))
  | .matchNat _ z s => valsHinted (if tl then h else .err) tl z ++ valsHinted (if tl then h else .err) tl s
  | .matchInd _ _ arms => arms.flatMap fun (_, t) => valsHinted (if tl then h else .err) tl t
  | .call f as _ => (valsHinted .err false f).map (fun (v, h, p) => (v, h, s!"call (head){p}")) ++
      as.flatMap fun a => match a with
        | .val v => [(v, .ty .unit, "call (argument, at the domain)")]
        | _ => (valsHinted .err false a).map fun (v, h, p) => (v, h, s!"call (argument){p}")
  | .eq A a b => [A, a, b].flatMap fun x => (valsHinted .err false x).map fun (v, h, p) => (v, h, s!"Eq{p}")
  | .id A a b => (valsHinted .err false A).map (fun (v, h, p) => (v, h, s!"Id (type){p}")) ++
      [a, b].flatMap fun x => (valsHinted (.ty A) false x).map fun (v, h, p) => (v, h, s!"Id (side){p}")
  | .prim "J" [A, a, b, P, hh, t] => [A, a, b, P, hh].flatMap (fun x => (valsHinted .err false x).map
      fun (v, h, p) => (v, h, s!"J (A..h){p}")) ++ (valsHinted (.ty .unit) false t).map fun (v, h, p) => (v, h, s!"J (term){p}")
  | .prim n as => as.flatMap fun x => (valsHinted .err false x).map fun (v, h, p) => (v, h, s!"prim {n}{p}")
  | .ctor _ _ _ ps as => (ps ++ as).flatMap fun x => (valsHinted (.ty .unit) false x).map fun (v, h, p) => (v, h, s!"ctor{p}")
  | .tind _ as => as.flatMap fun x => (valsHinted .err false x).map fun (v, h, p) => (v, h, s!"tind{p}")
  | .ref t => (valsHinted .err false t).map fun (v, h, p) => (v, h, s!"&A{p}")
  | .cong t u => [t, u].flatMap fun x => (valsHinted .err false x).map fun (v, h, p) => (v, h, s!"cong{p}")
  | _ => []

/-- What a hint-typed value means, by the checker's shadow: a type (`NoData`), a proof (`NoData`), data, or unknown. -/
def meansKind (st : MState) (v : Value) : String :=
  match v with
  | .tNat | .tUnit | .tEq .. | .tRef _ | .tPi .. | .sort _ | .tInd .. => "a type"
  | .proof => "⋆"
  | .sealed t => match runT' (sealedTypeQ 1000 t) st with
    | some (some (.sort _), _) => "a sealed type"
    | some (some T, _) => match runT' (isPropV 1000 T) st with
      | some (true, _) => "a sealed proof"
      | some (false, _) => match T with | .tPi .. => "a sealed function" | _ => "a sealed DATUM"
      | none => "a sealed program, sort unknown"
    | _ => "a sealed program, no type"
  | _ => "a label"

/-- lead121: `Steps.tokThru` (`Steps/Statements.lean`), mirrored: the token seen through borrows and global loans. -/
def tokThruS : Value → Bool
  | .proof => true
  | .borrow _ w => tokThruS w
  | .gloan _ w => tokThruS w
  | _ => false

/-- lead121 (WT00): the positions of `st` (every frame's bindings and temporaries) whose value holds, ANYWHERE (`anyAtom`:
under constructors, inside closures and sealed programs too), a borrow or a global loan whose content is DIRECTLY the
token (`borrow_l ⋆`, `gloan_l ⋆`), each with its value. -/
def wrapTokSites (st : MState) : List String := Id.run do
  let wt (v : Value) : Bool := v.anyAtom fun | .borrow _ .proof | .gloan _ .proof => true | _ => false
  let mut out : Array String := #[]
  for i in [0:st.env.size] do
    let fr := st.env[i]!
    for j in [0:fr.binds.size] do
      let b := fr.binds[j]!
      if wt b.val then out := out.push s!"frame {i} binding {j} ({b.hint.name}) = {clip b.val.pp 120}"
    for j in [0:fr.temps.size] do
      if wt fr.temps[j]! then out := out.push s!"frame {i} temporary {j} = {clip fr.temps[j]!.pp 120}"
  out.toList

/-- lead121 (WT01): `DropNotWrappedTokG`'s checker half (`Steps/Statements.lean`) at one drop of the join, from the state
`s` where `dropAtJoin 1000 q` starts (its body runs at fuel 999): `none` off the DATA case (no content, `⊥`, a borrow, a
token under a proof, a copy, or a run that fails); else whether, after the access along and inside the place and the log,
the binding's value is the token through its wrappers (`tokThru`) while the place's content is NOT the bare token (the
violation), whether the premise holds (the binding `tokThru`), with the binding's value and the content. -/
def wt01Check (q : Place) (s : MState) : Option (Bool × Bool × String) := Id.run do
  let (i, ss) := q.steps
  let some (pos, _) := runT' (varPos i) s | return none
  let some v := (valAt s.env pos).follow ss | return none
  if v == .bot || (v matches .borrow ..) then return none
  if v == .proof && (runT' (underProof q) s).map (·.1) != some false then return none
  let some (cp, s1) := runT' (copyRead 999 q) s | return none
  if cp then return none
  let some (_, s3) := runT' (do accessPath 999 q; accessInside 999 q; logEffect q "moves") s1 | return none
  let bv := valAt s3.env pos
  let c := bv.follow ss
  return some (tokThruS bv && c != some .proof, tokThruS bv, s!"binding {clip bv.pp 100}, content {c.map (clip ·.pp 60)}")

/-- lead121 (PD01): `PlaceDeclRootRunG` (`Steps/TableFacts.lean`) at one state: for every reading of the top frame taken
as the scope's top `du` (with the readings below it as `sc`), the procedure's `placeDeclD (.var 0) 1`
(`withLive true (placeDecl 1 [] (.var 0))`) at `scopeState st (du :: sc)` succeeds with `du`. The violations. -/
def pd01Viols (st : MState) : List String := Id.run do
  let mut out : List String := []
  let all := topReadingsE st
  for k in [0:all.length] do
    if let du :: rest := all.drop k then
      let r := (runT' (withLive true (placeDecl 1 [] (.var 0))) (scopeStateE st (du :: rest))).map (·.1)
      if r != some du then out := out ++ [s!"{declStr du} read {r.map declStr}"]
  out

/-- lead126 (WT02): the temporaries of `st` (every frame) whose value holds, ANYWHERE (`Value.loans`: inside data,
types, closures' and Π-types' code and captures, sealed programs), a loan `loan_l` or a mark `lent_l`: the design's
checker clause WF-T ("no temporary holds a loan or a mark", lead124 §1(a)). Each with its value. -/
def wt02Sites (st : MState) : List String := Id.run do
  let mut out : Array String := #[]
  for i in [0:st.env.size] do
    let fr := st.env[i]!
    for j in [0:fr.temps.size] do
      let v := fr.temps[j]!
      if !v.loans.isEmpty then out := out.push s!"frame {i} temporary {j} (loans {v.loans}) = {clip v.pp 120}"
  out.toList

/-- lead126 (WT03): at a closure formation (`t` a `fix`, the state the eval's entry), for each capture (`t.freeVars`, as
`capture` takes them): after the capture's own access (`accessPath`, `accessInside`, as `capture` runs them), if the
binding's content is a constructor value and the binding has a declared type, whether the typed branch's "captured
whole" test (`repackCheck` at that type, run with `typing` on, as `capture` runs it when `typing`) REFUSES it. Each:
(the binding's name, refused, the content). A capture whose access fails is skipped (the checker's run fails there). -/
def wt03Caps (st : MState) (t : Term) : List (String × Bool × String) := Id.run do
  let mut out : Array (String × Bool × String) := #[]
  let top := st.env.back!
  for o in t.freeVars do
    let nm := (top.binds[top.binds.size - 1 - o]?.map (·.hint.name)).getD s!"#{o}"
    let pre : M (Option Value × Value) := do
      let T0 ← bindTy? 10000 (← varPos o)
      accessPath 10000 (.var o); accessInside 10000 (.var o)
      pure (T0, ← content (.var o))
    match runT' pre st with
    | some ((some T, v@(.ind ..)), s1) =>
      let refused := (runT' (repackCheck 10000 "WT03" v T) { s1 with typing := true }).isNone
      out := out.push (nm, refused, clip v.pp 120)
    | _ => pure ()
  out.toList

/-- Ω's values with each binding's name, reading, stored type and proof flag (as V07's `envSig`). -/
def envSigE (e : Env) : List (Pos × Value × String) :=
  (posVals e).map fun (q, x) => (q, x, match q with
    | .bind f i => match e[f]? with
      | some fr => match fr.binds[i]? with
        | some bd => s!"{bd.hint.name}:{declStr bd.decl}:{bd.ty.map (·.pp)}:{bd.proof}"
        | none => ""
      | none => ""
    | _ => "")

/-- `Kern` (`Steps/FormKern.lean`): the kernel equal (Ω up to temporaries' stored types; the [Rec] stack). -/
def kernEq (a b : MState) : Bool :=
  envSigE a.env == envSigE b.env && a.globals.length == b.globals.length && a.inds.length == b.inds.length &&
  a.nextLoan == b.nextLoan && a.nextAbs == b.nextAbs && a.absTy == b.absTy && a.absDecl == b.absDecl &&
  a.refs == b.refs && a.etaRefs == b.etaRefs && a.goal == b.goal && a.neutrals == b.neutrals &&
  a.liveScope == b.liveScope && a.recStack.length == b.recStack.length && (a.recStack.zip b.recStack).all fun (x, y) => recEq x y

/-- The tests at one recorded run: its entry `o`, and its successful exit (value in flight, end state), if any. -/
def testRun (tab0 : Std.HashMap String CStat) (inv : Bool) (gamma : List String) (w : String) (o : OpenE)
    (ex? : Option (Option (Value × Option Value) × MState)) : Std.HashMap String CStat × Bool × Bool := Id.run do
  let mut tab := tab0
  -- lead79: whether `Inv` failed at the entry (E05) and at the exit with the value in flight (X08), for `seamPass`
  let mut entryBad := false
  let mut exitBad := false
  let a := o.st
  let n := a.absTy.size
  let t := o.t
  let typedS := ownStr o.own
  let erasedS := match ex? with
    | some (_, b) => if o.own.isNone then "tail" else if b.lastErased then "erased" else "not erased"
    | none => "failed"
  let privS := if a.privateDepth > 0 then "private" else "public"
  let modeS := if modeR a then "" else s!" EXCLUDED-MODE(head {a.headEval}, copying {a.copying}, inPlace {a.inPlace})"
  let gate := modeR a && ex?.isSome && (a.privateDepth == 0 || o.firstPrivOwn == some false)
  let cls := s!"{former t} | {typedS} | {erasedS} | {privS}{modeS}{if o.chain.isEmpty then "" else s!" | via {o.chain}"}{if gate then " | GATED" else ""}"
  let exs (d : String) := s!"{w}: {former t} [{typedS}, {erasedS}, {privS}{modeS}, depth {a.depth}] called from {o.caller}: {clip d 300}; term {clip (t.pp []) 160}"
  let P := if o.own.isSome then "E" else "T"
  -- a run the statement's mode excludes (a head evaluation, a copy, a read in place) is tallied apart: `~ ` before its key
  let ex0 := if modeR a then "" else "~ "
  -- the entry conditions
  tab := noteC tab s!"{P}01 ModeR (no head evaluation, not copying, not in place)" (!modeR a) cls w (exs "")
  let tnBad := if o.own.isSome then o.own == some true && a.tailNext else a.tailNext
  tab := noteC tab s!"{ex0}{P}02 {if o.own.isSome then "typed → " else ""}tailNext = false" tnBad cls w (exs "")
  tab := noteC tab s!"{ex0}{P}03 0 < env.size" (a.env.size == 0) cls w (exs "")
  if o.own.isSome then
    let tdBad := match a.tailDecl with | none => false | some d => declOfAt a t != some d
    tab := noteC tab s!"{ex0}E04 tailDecl = none ∨ the table's reading of t" tdBad cls w
      (exs s!"tailDecl {a.tailDecl.map declStr}, declOf {(declOfAt a t).map declStr}")
  else
    tab := noteC tab s!"{ex0}T04 tailDecl = none" a.tailDecl.isSome cls w (exs s!"tailDecl {a.tailDecl.map declStr}")
  if inv then
    let an := normE a
    for c in invClauses do
      let vs := (c.check an).filter (invKind c)
      if !vs.isEmpty then entryBad := true
      tab := noteC tab s!"{ex0}{P}05 Inv (Pre.inv at the kernel): {c.name}" (!vs.isEmpty) cls w
        (exs (", ".intercalate (vs.take 2 |>.map fun v => s!"{v.kind}: {v.detail}")))
    -- lead121 (WT00, REPORT; `OPEN.md` row 242): at the same entry states as the E05/T05 walk, a binding's or a temporary's
    -- value holding ANYWHERE a borrow or a global loan whose content is directly the token. Zero on the whole suite: the
    -- orchestrator's invariant clause "no borrow or global loan wraps the token"; else the examples name the programs.
    -- Its class: run kind, under an erasure boundary (`erasedDepth > 0`) or not, privacy, covered (GATED) or not.
    let wt := wrapTokSites a
    tab := noteC tab s!"{ex0}WT00 (report) a borrow or a global loan whose content is the token directly, in a binding's or a temporary's value"
      (!wt.isEmpty) s!"{typedS} | {if a.erasedDepth > 0 then "under erasure" else "not under erasure"} | {privS}{modeS}{if gate then " | GATED" else ""}"
      w (exs s!"{wt.length} sites: {wt.take 2}")
    -- lead126 (WT02, REPORT): the design's WF-T (lead124 §1(a), §4(ii)): a temporary's value holding a loan or a mark
    -- anywhere. Zero on the whole suite: WF-T can enter `Pre`'s well-formedness bundle; else the examples name the runs.
    let w2 := wt02Sites a
    tab := noteC tab s!"{ex0}WT02 (report) WF-T: a temporary's value holds a loan or a mark (anywhere)"
      (!w2.isEmpty) s!"{typedS} | {privS}{modeS}{if gate then " | GATED" else ""}"
      w (exs s!"{w2.length} sites: {w2.take 5}")
  -- lead126 (WT03, REPORT): the design's open route (lead124 §4(i)): at a closure formation in a run that is NOT
  -- type-checking (`typing` off: `capture` repacks no capture), each capture whose binding's content is a constructor
  -- value (tested = selected), refused by the typed branch's "captured whole" test (`repackCheck`) (violation = refused).
  if t matches .fix .. then
    if !a.typing then
      let caps := wt03Caps a t
      tab := noteC tab s!"{ex0}WT03a (report) untyped closure formations (tested), with a capture holding a constructor value (violated)"
        (!caps.isEmpty) s!"{typedS} | {privS}{modeS}{if gate then " | GATED" else ""}" w
        (exs s!"{caps.map fun (nm, r, vs) => s!"{nm}{if r then " REFUSED" else ""} = {vs}"}")
      for (nm, refused, vs) in caps do
        tab := noteC tab s!"{ex0}WT03 (report) an untyped closure formation: a capture's constructor-value content that the typed [Repack] refuses (tested = selected)"
          refused s!"{typedS} | {privS}{modeS}{if gate then " | GATED" else ""}" w (exs s!"capture {nm} = {vs}")
  -- lead121 (PD01, GATING; `OPEN.md` row 243): `PlaceDeclRootRunG` at every recorded entry state, every top reading as `du`
  let pdv := pd01Viols a
  tab := noteC tab "PD01 PlaceDeclRootRunG: placeDeclD (.var 0) 1 at scopeState st (du :: sc) reads du (every top reading)"
    (!pdv.isEmpty) cls w (exs s!"{pdv.take 2}")
  tab := noteC tab s!"{ex0}{P}06 RecTie.glob (every [Rec] entry is a global's)" (!a.recStack.all (·.fn matches .gfn _)) cls w (exs "")
  tab := noteC tab s!"{ex0}{P}07 RecTie.below ([Rec] entries' unknowns below the counter)"
    (a.recStack.any fun c => c.entries.any fun | some σ => σ ≥ n | none => false) cls w (exs "")
  let gl := (a.recStack.filterMap fun c => match c.fn with | .gfn g => some g | _ => none).eraseDups
  tab := noteC tab s!"{ex0}{P}08 RecTie.cur/on's shadow (one global on the [Rec] stack)" (gl.length > 1) cls w (exs s!"{gl}")
  tab := noteC tab s!"{ex0}{P}09 absBelow" ((termCodeVals t).any (absAbove n)) cls w (exs "")
  let ra := absReachAbove a t
  tab := noteC tab s!"{ex0}{P}10 EmbTyped's shadow (AbsReach below the counter)" (!ra.isEmpty) cls w (exs s!"{ra}")
  let sc := stCleanViols a
  tab := noteC tab s!"{ex0}{P}12 StClean" (!sc.isEmpty) cls w (exs s!"{sc}")
  let dv := d111Viols a t
  for nm in ["a borrow below a root in Ω", "a borrow below a root in an embedded value", "a borrow below a root in a global",
      "a borrow in a record", "a borrow value in a type"] do
    tab := noteC tab s!"{ex0}{P}12d D111 invariant: {nm} (report)" (dv.contains nm) cls w (exs "")
  let ev := (termCodeVals t).flatMap fun v => (evTests a v).map (· ++ s!" in {clip v.pp 80}")
  tab := noteC tab s!"{ex0}{P}13 valsOk EmbOk" (!ev.isEmpty) cls w (exs s!"{ev.take 2}")
  tab := noteC tab s!"{ex0}{P}15 hasHolePrim = false" (hasHoleE t) cls w (exs "")
  let sf := sealedFreeViols a
  let dB := if a.depth == 0 then "0" else if a.depth == 1 then "1" else "2+"
  tab := noteC tab s!"{ex0}S01 sealed_loanFree's conclusion at entry, depth {dB}" (!sf.isEmpty) cls w (exs s!"{sf.take 2}")
  if o.own.isSome then
    let (hint, given) := o.hg
    tab := noteC tab s!"{ex0}E11 HintBelow" (hint.any (absAbove n)) cls w (exs s!"{hint.map (clip ·.pp 120)}")
    tab := noteC tab s!"{ex0}E14 EvalClean.hintC (OptTyClean hint)" (!optTyCleanE n hint) cls w (exs s!"{hint.map (clip ·.pp 120)}")
    tab := noteC tab s!"{ex0}E16 OptTyClean given" (!optTyCleanE n given) cls w (exs s!"{given.map (clip ·.pp 120)}")
  -- the conclusion, at a successful evaluation's exit
  match o.own, ex? with
  | some _, some (some (v, T?), b) =>
    let bad1 := a.headEval != b.headEval || a.copying != b.copying || a.inPlace != b.inPlace || a.erasedDepth != b.erasedDepth
    tab := noteC tab s!"{ex0}X01 Kept.mode" bad1 cls w (exs s!"erasedDepth {a.erasedDepth}→{b.erasedDepth}")
    tab := noteC tab s!"{ex0}X02 Kept.size (frames)" (a.env.size != b.env.size) cls w (exs s!"{a.env.size}→{b.env.size}")
    tab := noteC tab s!"{ex0}X03 Kept.top (top frame's readings)" (topReadingsE a != topReadingsE b) cls w (exs "")
    let stk := a.recStack.length == b.recStack.length && (a.recStack.zip b.recStack).all fun (x, y) => recEq x y
    tab := noteC tab s!"{ex0}X04 Kept.stack ([Rec] stack)" (!stk) cls w (exs "")
    tab := noteC tab s!"{ex0}X05 Ext.abs (counter of unknowns grows)" (b.absTy.size < a.absTy.size) cls w (exs "")
    tab := noteC tab s!"{ex0}X06 Ext.lab (label counter grows)" (b.nextLoan < a.nextLoan) cls w (exs "")
    tab := noteC tab s!"{ex0}X07 CtxS's shadow (declarations and globals unchanged)"
      (a.inds.length != b.inds.length || a.globals.length != b.globals.length) cls w (exs "")
    if inv then
      let bn := normE (withFlight b (some (v, T?)))
      let b0 := normE b
      for c in invClauses do
        let vs := (c.check bn).filter (invKind c)
        let only := !vs.isEmpty && ((c.check b0).filter (invKind c)).isEmpty
        if !vs.isEmpty then exitBad := true
        tab := noteC tab s!"{ex0}X08 Inv at st'.withTempT v T? (kernel): {c.name}" (!vs.isEmpty) cls w
          (exs s!"{if only then "[ONLY WITH THE VALUE IN FLIGHT] " else ""}v = {clip v.pp 100} : {T?.map (clip ·.pp 80)}; {", ".intercalate (vs.take 2 |>.map fun v => s!"{v.kind}: {v.detail}")}")
    tab := noteC tab s!"{ex0}X09 DecTab's shadow (the reading of t the same at the end)" (declOfAt a t != declOfAt b t) cls w
      (exs s!"{(declOfAt a t).map declStr} → {(declOfAt b t).map declStr}")
    tab := noteC tab s!"{ex0}X10 (report) the goal syntactically unchanged" (a.goal != b.goal) cls w (exs "")
    tab := noteC tab s!"{ex0}X11 (MachineClean) the returned value and type clean"
      (!valCleanE b.absTy.size v || !optTyCleanE b.absTy.size T?) cls w (exs s!"{clip v.pp 100} : {T?.map (clip ·.pp 80)}")
  | _, _ => pure ()
  -- mc7 (RULING-mc7-4): the third whole-checker fact's row, report first, by role (E: an evaluation, which returns its value
  -- and leaves the stack; T: a tail check, whose exit is the leaf where its continuation runs): (H0) every frame present at
  -- entry has the same number of temporaries at exit; (L0) a temporary present at entry with no loan and no mark has none
  -- at exit where it remains
  if let some (_, b) := ex? then
    let hv := tempsCountViols a b
    tab := noteC tab s!"{ex0}{P}H0 (report) temporaries: every entry frame's count kept" (!hv.isEmpty) cls w (exs s!"{hv.take 3}")
    let lv := tempsLoanViols a b
    tab := noteC tab s!"{ex0}{P}L0 (report) temporaries: loan- and mark-freedom kept" (!lv.isEmpty) cls w (exs s!"{lv.take 2}")
    -- lead87 (RULING-87-6 (a)): TM01 (an evaluation, E) / TM02 (a tail check's own exit, T): the clause's runnable half
    -- lead87 (RULING-87-6, 3): TM04, can a waiting label-free temporary hold a loan or a mark (a value whose meaning is
    -- read at the futures, or a sealed program with a hole)?
    let isB : Value → Bool := fun | .borrow .. => true | _ => false
    let lt := (a.env.toList.flatMap (·.temps.toList)).filter fun v => !isB v && v.anyAtom isLoanAtom
    tab := noteC tab s!"{ex0}TM04 (report) a waiting label-free temporary holding a loan or a mark at entry"
      (!lt.isEmpty) cls w (exs s!"{lt.take 2 |>.map (clip ·.pp 100)}")
    -- TM05 (report): a waiting label-free temporary REWRITTEN across the run (the clause's content met)
    let rw := (List.range a.env.size).flatMap fun f => match a.env[f]?, b.env[f]? with
      | some fa, some fb => (List.range fa.temps.size).filterMap fun i => match fa.temps[i]?, fb.temps[i]? with
        | some x, some y => if !isB x && x != y then some s!"{clip x.pp 60} ↦ {clip y.pp 60}" else none
        | _, _ => none
      | _, _ => []
    tab := noteC tab s!"{ex0}TM05 (report) a waiting label-free temporary rewritten across the run" (!rw.isEmpty) cls w
      (exs s!"{rw.take 2}")
    let tv := tmViols a b
    tab := noteC tab s!"{ex0}TM0{if P == "T" then "2" else "1"} the twelfth change's positions: a label-free temporary of the entry at the exit, same frame and index, label-free"
      (!tv.isEmpty) (s!"{cls} | {tv.take 2}") w (exs s!"{tv.take 3}")
    -- lead88 (RULING-88-1, 1): the uniform clause at the temporaries holding a label
    let (tlp, tll, tlr, tln, tlb) := tlScan a b
    tab := noteC tab s!"{ex0}TL00{P} (report) a waiting temporary holding a label at entry" (tln > 0) cls w (exs s!"{tln}")
    tab := noteC tab s!"{ex0}TL02{P} the two-case clause: a label-holder holds the SAME label at the exit, or ⊥ only at a positive private depth; ⊥ kept ⊥"
      (!tll.isEmpty) (s!"{cls} | {tll.take 2}") w (exs s!"{tll.take 3}")
    tab := noteC tab s!"{ex0}TL05{P} (report) case (b): a label-holder ended inside a copy" (!tlb.isEmpty) (s!"{cls} | {tlb.take 2}") w (exs s!"{tlb.take 3}")
    -- lead89 (RULING-89-3), lead90: the call's clause's runnable half (DERIVED since lead90): across a whole call, the entry's temporaries
    -- at the same positions, label-free ones label-free, label-holders the same label or ⊥ only inside a copy
    if t matches .call .. then
      -- lead90: `LemmaCallRunG`'s checker conjunct: a call read as a proof runs on a private copy and leaves every
      -- temporary of the entry as it was (an evaluation, E: a tail check's own exit pops its frame)
      if P == "E" && (declOfAt a t).map (·.isProof) == some true then
        let lc := (List.range a.env.size).flatMap fun f => match a.env[f]?, b.env[f]? with
          | some fa, some fb => (List.range fa.temps.size).filterMap fun i =>
              if fa.temps[i]? == fb.temps[i]? then none else some s!"#{f}.{i}"
          | some _, none => [s!"frame {f} gone"]
          | _, _ => []
        tab := noteC tab s!"{ex0}LC01 LemmaCallRunG: a call read as a proof leaves every temporary of the entry as it was"
          (!lc.isEmpty) cls w (exs s!"{lc.take 3}")
      tab := noteC tab s!"{ex0}TM03c the call's clause (derived, lead90): across a call, every label-free temporary at the same position, label-free"
        (!tv.isEmpty) (s!"{cls} | {tv.take 2}") w (exs s!"{tv.take 3}")
      tab := noteC tab s!"{ex0}TL03c the call's clause (derived, lead90): across a call, a label-holder at the same position with the SAME label, or ⊥ only at a positive private depth"
        (!tlp.isEmpty || !tll.isEmpty) (s!"{cls} | {tlp.take 1} {tll.take 1}") w (exs s!"{tlp.take 2} {tll.take 2}")
    if tln > 0 then
      tab := noteC tab s!"{ex0}TL01{P} a label-holding temporary of the entry at the exit, same frame and index"
        (!tlp.isEmpty) (s!"{cls} | {tlp.take 2}") w (exs s!"{tlp.take 3}")
      tab := noteC tab s!"{ex0}TL03{P} (report) a label-holding temporary of the entry rewritten across the run"
        (!tlr.isEmpty) cls w (exs s!"{tlr.take 2}")
      -- TL04 (report): a waiting label-holding temporary whose CONTENT holds a loan or a mark at entry (its meaning read
      -- at the futures; TM04's analogue)
      let lc := (a.env.toList.flatMap (·.temps.toList)).filter fun v => match v with
        | .borrow _ c => c.anyAtom isLoanAtom | _ => false
      tab := noteC tab s!"{ex0}TL04{P} (report) a waiting label-holding temporary whose content holds a loan or a mark"
        (!lc.isEmpty) cls w (exs s!"{lc.take 2 |>.map (clip ·.pp 100)}")
  -- lead89 (RULING-89-1): `EvalRetLFG`, the value a successful evaluation (a tail check's own exit: its continuation's
  -- leaf) returns holds no loan, no mark and no borrow below its root; by the run's mode
  if let some (some (v, _), _) := ex? then
    let md := if a.copying then "copying" else if a.erasedDepth > 0 then "erased" else "runtime"
    let lf := !v.anyAtom isLoanAtom
    let dr := !v.borrowBelowRoot
    tab := noteC tab s!"EV01{P} EvalRetLFG: the returned value holds no loan, no mark, no borrow below its root | {md}"
      (!lf || !dr) s!"{cls} | {if lf then "" else "loan/mark "}{if dr then "" else "deep borrow"}" w (exs s!"{clip v.pp 120}")
  -- lead89 (RULING-89-1): `KeptOrEnded` at `&p` (`borrowPlace`, then `openWrite` with the new borrow waiting), from the
  -- evaluation's entry (the arm's reads before them write no temporary)
  if let .borrow pl := t then
    if let some (bv, s1) := runT' (borrowPlace 1000 pl) a then
      tab := korNote tab "KO05" "borrowPlace (whole profile)" (profS a) a s1 cls w (exs "")
      if let some (_, s2) := runT' (pushTemp bv none "borrow") s1 then
        if let some (_, s3) := runT' (openWrite 1000 pl) s2 then
          tab := korNote tab "KO06" "openWrite (whole profile)" (profS s2) s2 s3 cls w (exs "at &p")
  -- `CtxS.inds`'s shadow: the state's declarations are a prefix of the whole program's (`gamma`, by name)
  tab := noteC tab s!"{ex0}{P}18 CtxS.inds's shadow (the declarations a prefix of the program's)"
    (!(a.inds.map (·.name)).isPrefixOf gamma) cls w (exs s!"{a.inds.map (·.name)} against {gamma}")
  -- lead88 (RULING-88-3): `CtxS.noRefField`'s shadow: no declaration of the state has a field declared a borrow type
  let refF := a.inds.filter fun d => d.ctors.any fun (_, fs) => fs.any fun (_, FT) => FT matches .ref _
  tab := noteC tab s!"{ex0}{P}19 CtxS.noRefField's shadow (no declaration has a field declared a borrow type)"
    (!refF.isEmpty) cls w (exs s!"{refF.map (·.name)}")
  -- `TailAt`'s conclusion at the LEAF where the continuation runs: this evaluation is the tail check's own
  -- `eval t; k v T`, so its exit is the leaf, compared with the tail check's entry `st0`
  match o.tailEntry, ex? with
  | some st0, some (some (v, T?), b) =>
    tab := noteC tab s!"{ex0}L01 leaf: a type returned (T = some _)" T?.isNone cls w (exs "")
    let bad1 := st0.headEval != b.headEval || st0.copying != b.copying || st0.inPlace != b.inPlace ||
      st0.erasedDepth != b.erasedDepth
    tab := noteC tab s!"{ex0}L02 leaf: Kept.mode" bad1 cls w (exs "")
    tab := noteC tab s!"{ex0}L03 leaf: Kept.size" (st0.env.size != b.env.size) cls w (exs s!"{st0.env.size}→{b.env.size}")
    let tvL := tmViols st0 b
    tab := noteC tab s!"{ex0}TM02L the twelfth change's positions at the tail check's LEAF (entry to leaf)"
      (!tvL.isEmpty) (s!"{cls} | {tvL.take 2}") w (exs s!"{tvL.take 3}")
    let (tlpL, tllL, tlrL, tlnL, _) := tlScan st0 b
    if tlnL > 0 then
      tab := noteC tab s!"{ex0}TL01L a label-holding temporary at the tail check's LEAF, same frame and index"
        (!tlpL.isEmpty) (s!"{cls} | {tlpL.take 2}") w (exs s!"{tlpL.take 3}")
      tab := noteC tab s!"{ex0}TL02L the two-case clause at the tail check's LEAF: the SAME label, or ⊥ only at a positive private depth; ⊥ kept ⊥"
        (!tllL.isEmpty) (s!"{cls} | {tllL.take 2}") w (exs s!"{tllL.take 3}")
      tab := noteC tab s!"{ex0}TL03L (report) a label-holding temporary rewritten from the tail check's entry to its LEAF"
        (!tlrL.isEmpty) cls w (exs s!"{tlrL.take 2}")
    tab := noteC tab s!"{ex0}L04 leaf: Kept.top" (topReadingsE st0 != topReadingsE b) cls w (exs "")
    let stk := st0.recStack.length == b.recStack.length && (st0.recStack.zip b.recStack).all fun (x, y) => recEq x y
    tab := noteC tab s!"{ex0}L05 leaf: Kept.stack" (!stk) cls w (exs "")
    tab := noteC tab s!"{ex0}L06 leaf: Ext's counters grow" (b.absTy.size < st0.absTy.size || b.nextLoan < st0.nextLoan) cls w (exs "")
    tab := noteC tab s!"{ex0}L07 (report) leaf: the goal syntactically unchanged" (st0.goal != b.goal) cls w (exs "")
    if inv then
      let bn := normE (withFlight b (some (v, T?)))
      for c in invClauses do
        let vs := (c.check bn).filter (invKind c)
        tab := noteC tab s!"{ex0}L08 leaf: Pre.inv at stl.withTempT v (some T) (kernel): {c.name}" (!vs.isEmpty) cls w
          (exs s!"v = {clip v.pp 100}; {", ".intercalate (vs.take 2 |>.map fun v => s!"{v.kind}: {v.detail}")}")
  | _, _ => pure ()
  -- `ValsP`'s shadow (RULING-77-T1; a REPORT): at a gated entry, every embedded value the reference types by the hint
  if gate then
    let refused := (valsUnder "the root (.val)" t).filterMap fun (v, par) =>
      (valsPRefused a v).map fun k => (k, par, v)
    tab := noteC tab "V01 ValsP's shadow (gating): a gated run embedding a value ValsP refuses whatever the state"
      (!refused.isEmpty) cls w (exs s!"{refused.take 2 |>.map fun (k, par, v) => s!"{k} under {par}: {clip v.pp 80}"}")
    for (k, par) in (refused.map fun (k, par, _) => (k, par)).eraseDups do
      tab := noteC tab s!"V02 ValsP's shadow (gating): {k} under {par} | {typedS}" true cls w
        (exs s!"{((refused.filter fun (k', p', _) => k' == k && p' == par).head?.map fun (_, _, v) => clip v.pp 80).getD ""}")
  -- lead78: V04 (a report): each embedded value the reference tests at the hint, with the reference's hint at it and
  -- what it means (at err, only a type or a proof is good). The strengthened (WF16) is the invariant's (H) mirror.
  if modeR a then
    let root : HintC := match o.hg.1 with | some _ => .outer | none => .err
    for (v, h, p) in valsHinted root (o.own == none) t do
      if hintTypedV v then
        let mk := meansKind a v
        let atErr := match h with | .err => true | _ => false
        let bad := atErr && (mk == "a sealed DATUM" || mk == "a sealed program, no type" || mk == "a sealed program, sort unknown" || mk == "a label")
        tab := noteC tab s!"V04 (report) {mk} at hint {h.str} under {if p.isEmpty then s!"the root (called from {o.caller})" else p} | {typedS}{if gate then " | gated" else ""}"
          bad cls w (exs s!"{clip v.pp 100}")
  -- lead78 (task 2): `ParamRootFitG`'s consequence, wider: every binding of the top frame passes the root test against
  -- its reading (`Machine.fitsWhy`, or the one failure `fitsReport` does not report: an inductive the state lacks)
  if modeR a then
    let badB : List Binding := match a.env[a.env.size - 1]? with
      | some fr => fr.binds.toList.filter fun (b : Binding) => match Ochr.fitsWhy b.decl b.val with
        | none => false
        | some (_, some nm) => a.inds.any (·.name == nm)
        | some (_, none) => true
      | none => []
    tab := noteC tab s!"V06 (report) a top-frame binding failing the root test (wider than ParamRootFitG) | {typedS} | {privS}" (!badB.isEmpty) cls w
      (exs s!"{badB.take 1 |>.map fun (b : Binding) => s!"{b.hint.name} : {declStr b.decl} = {clip b.val.pp 80}"}")
  -- lead170: VK01e's census (VK01f, REPORT): every recorded run whose hint is DEFERRED, any term, any outcome, so that
  -- VK01e's count of `.val` runs reads against how many runs see a deferred hint at all
  if (match o.hg.1 with | some (.sealed (.prim "⋄hint" (.val _ :: _))) => true | _ => false) then
    let okS : String := match ex? with | some (some _, _) => "succeeded" | _ => "no successful exit"
    tab := noteC tab s!"VK01f (report) census: recorded runs at a deferred hint (any term) | {former t} | {typedS} | {if modeR a then "plain mode" else "not plain mode"} | {okS}"
      true cls w ""
    -- lead170 (the orchestrator's ruling by measurement, 23 December): DH01 (GATING): every evaluation under a
    -- deferred hint is UNTYPED and wants NO type, so the `.val` arm returns `(v, none)` before it forces the hint
    -- (Machine.lean's `if !typed && !want then return (v, none)`). The arm's `want` is `wanted` = `wantHere`, which
    -- `evalAt` sets at its entry to `typed || wantTy`; the recorded state is `evalAt`'s ENTRY (`coreEntryE`), so the
    -- want is `o.own == some true || a.wantTy`, as VK03 reads it. Violated: the run is typed, or a type is wanted.
    let typedE := o.own == some true
    let wantE := typedE || a.wantTy
    let whyS : String := if typedE then "typed" else if a.wantTy then "untyped, type wanted" else "untyped, no type wanted"
    let okS' : String := match ex? with | some (some _, _) => "succeeded" | _ => "no successful exit"
    tab := noteC tab s!"DH01 (gat·ing) an evaluation under a deferred hint is untyped and wants no type | {former t} | {okS'} | {whyS}{if gate then " | GATED" else ""}"
      wantE cls w (exs s!"{clip (t.pp []) 80} at {clip (o.hg.1.map (·.pp)).get! 80}; caller {o.caller}")
  -- lead78 (task 3): the checker's inversion at `.val w` (V07: what the end state adds to the start; V08: the value
  -- returned is `w`; V09: the type returned, against the hint), by kind of value, at every successful plain-mode run
  if let (.val w0, some (some (v, T?), b)) := (t, ex?) then
    if modeR a then
      let k := valKind w0 (some T?)
      let gS := if gate then " | gated" else ""
      let na := normE a
      let nb := normE b
      let pfx {α} [BEq α] (x y : List α) : Bool := x.isPrefixOf y
      let sub {α} [BEq α] (x y : List α) : Bool := x.all (y.contains ·)
      let mut diffs : List String := []
      let envSig (e : Env) : List (Pos × Value × String) :=
        (posVals e).map fun (q, x) => (q, x, match q with
          | .bind f i => match e[f]? with
            | some fr => match fr.binds[i]? with
              | some bd => s!"{bd.hint.name}:{declStr bd.decl}:{bd.ty.map (·.pp)}:{bd.proof}"
              | none => ""
            | none => ""
          | _ => "")
      if envSig na.env != envSig nb.env then diffs := diffs ++ ["env"]
      if na.globals.length != nb.globals.length then diffs := diffs ++ ["globals"]
      if na.inds.length != nb.inds.length then diffs := diffs ++ ["inds"]
      if na.nextLoan != nb.nextLoan then diffs := diffs ++ ["nextLoan"]
      if !pfx na.absTy.toList nb.absTy.toList then diffs := diffs ++ ["absTy (old entry changed)"]
      if !pfx na.absDecl.toList nb.absDecl.toList then diffs := diffs ++ ["absDecl (old entry changed)"]
      if !sub na.refs nb.refs then diffs := diffs ++ ["refs (old record lost)"]
      if !sub na.etaRefs nb.etaRefs then diffs := diffs ++ ["etaRefs (old record lost)"]
      if !sub na.neutrals nb.neutrals then diffs := diffs ++ ["neutrals (old record lost)"]
      if na.goal != nb.goal then diffs := diffs ++ ["goal"]
      if na.liveScope != nb.liveScope then diffs := diffs ++ ["liveScope"]
      let newAbs := nb.absTy.size - na.absTy.size
      let newRefs := nb.refs.length - na.refs.length
      let newEta := nb.etaRefs.length - na.etaRefs.length
      let newNeu := nb.neutrals.length - na.neutrals.length
      let leftover := (if newAbs > 0 then ["new unknowns"] else []) ++ (if newRefs > 0 then ["new refs"] else []) ++
        (if newEta > 0 then ["new etaRefs"] else []) ++ (if newNeu > 0 then ["new neutrals"] else [])
      tab := noteC tab s!"V07 (report) .val: the end state changes more than new entries and records | {k} | {typedS}{gS}"
        (!diffs.isEmpty) cls w (exs s!"{diffs}")
      tab := noteC tab s!"V07b (report) .val leftovers: {if leftover.isEmpty then "none" else ", ".intercalate leftover} | {k} | {typedS}{gS}"
        true cls w (exs s!"+{newAbs} unknowns, +{newRefs} refs, +{newEta} etaRefs, +{newNeu} neutrals: {clip w0.pp 80}")
      -- lead170 (the orchestrator's follow-up on OPEN.md row 98): VK01e (REPORT): `ValInvG`'s kernel conjunct (`Kern st st'`,
      -- mirrored by `kernEq`) at EVERY successful plain-mode `.val` run whose hint is DEFERRED (`deferredHint?` some: the
      -- shape `forceHint` computes), ANY value: the `.val` arm forces the hint before it looks at the value (typed, or
      -- untyped with `want`), on a private copy whose `restoreKeep` keeps new unknowns. Violated: the kernel differs.
      let deferredH : Bool := match o.hg.1 with | some (.sealed (.prim "⋄hint" (.val _ :: _))) => true | _ => false
      if deferredH then
        let kOk := kernEq a b
        tab := noteC tab s!"VK01e (report) .val at a deferred hint: the kernel changes (ValInvG's Kern) | {k} | {typedS}{gS}"
          (!kOk) cls w (exs s!"+{newAbs} unknowns, kernel equal {kOk}, diffs {diffs}: {clip w0.pp 60} at {clip (o.hg.1.map (·.pp)).get! 100}")
      tab := noteC tab s!"V08 (report) .val: the value returned is not w | {k} | {typedS}{gS}" (v != w0) cls w
        (exs s!"{clip w0.pp 80} returned {clip v.pp 80}")
      -- V09 (GATING since the twelfth change, docs/31 D398): at a CHECKED run the checker's type is of the kind the
      -- reference's can agree with: a value the reference types by the hint (`⋆`, `⊥`) typed by the hint; a type value
      -- by a sort (its own universe); a sealed program by its own typing (`sealedType?`)
      let tyBad := o.own == some true && match T?, w0 with
        | some T, .proof => some T != o.hg.1
        | some T, .bot => some T != o.hg.1
        | some T, .tNat | some T, .tUnit | some T, .tEq .. | some T, .tRef _ | some T, .tPi .. | some T, .sort _
        | some T, .tInd .. => !(T matches .sort _)
        | some T, .sealed tt => (runT' (sealedTypeQ 1000 tt) a).map (·.1) != some (some T)
        | _, _ => false
      tab := noteC tab s!"V09 .val's type at a checked run: of a kind the reference's cannot agree with | {k} | {typedS}{gS}"
        tyBad cls w (exs s!"{clip w0.pp 60} : {T?.map (clip ·.pp 60)} (hint {o.hg.1.map (clip ·.pp 60)})")
      -- V09b (report): an UNCHECKED run that wants a type and whose sealed program the checker cannot type falls back to
      -- the hint, where the reference types the program by its own run (agreement: the run's type means the hint)
      if o.own == some false then
        if let (some T, .sealed tt) := (T?, w0) then
          let fb := (runT' (sealedTypeQ 1000 tt) a).map (·.1) != some (some T)
          tab := noteC tab s!"V09b (report) unchecked .val of a sealed program typed by the hint (the checker's fallback) | {typedS}{gS}"
            fb cls w (exs s!"{clip w0.pp 60} : {clip T.pp 60}")
      -- V11 (report; `SortLevelG`'s shadow, docs/31 D398): the checker's sort of a type value agrees with its other
      -- readings of the same type: `sortOf v = 0` exactly at a proposition (`isPropV`); `&A`'s sort is `A`'s (the model
      -- reads `&A` as `A`)
      if w0.isTyValS then
        let so := (runT' (sortOf 1000 w0) a).map (·.1)
        let ip := (runT' (isPropV 1000 w0) a).map (·.1)
        let bad1 := match so, ip with | some l, some p => (l == 0) != p | _, _ => true
        let bad2 := match w0 with
          | .tRef A => (runT' (sortOf 1000 A) a).map (·.1) != so
          | _ => false
        tab := noteC tab s!"V11 (report) SortLevelG's shadow: sortOf against isPropV / &A against A | {k} | {typedS}{gS}"
          (bad1 || bad2) cls w (exs s!"{clip w0.pp 60}: sortOf {so}, isPropV {ip}")
        -- lead121 (V11t): where the run returns a type for the type value, it is `Sort l` with `l` the checker's `sortOf`
        -- at the run's entry. GATING since lead125: the checker half of splitting `SortLevelG`, `SortTyCkG`
        -- (StepValFacts.lean; a failing `sortOf` is counted violated, more than the fact asks)
        if let some T := T? then
          tab := noteC tab s!"V11t SortTyCkG (checker half): a type value's returned type is Sort of its sortOf | {typedS}{gS}"
            (match so with | some l => T != .sort l | none => true) cls w (exs s!"{clip w0.pp 60} : {clip T.pp 60}, sortOf {so}")
      -- V10 (RULING-78-T3B (a)): an UNCHECKED root `.val w` the reference types by the hint must be good at the hint
      -- the CHECKER hands (`none`: the error type). Since the twelfth change only `⋆` is hint-typed (`⊥` is good at every
      -- type): good at `err` (no data), at a hint good iff a true proposition (shadow: the hint is a proposition).
      -- V10a: the same as landed by the eleventh change (type values and non-Π sealed programs hint-typed too).
      if o.own == some false then
        let sk := match w0 with
          | .sealed tt => match runT' (sealedTypeQ 1000 tt) a with
            | some (some (.sort _), _) => "a sealed type"
            | some (some T, _) => match runT' (isPropV 1000 T) a with
              | some (true, _) => "a sealed proof"
              | _ => match T with | .tPi .. => "a sealed function" | _ => "a sealed datum"
            | _ => "a sealed program, no type"
          | _ => k
        let propHint := match o.hg.1 with
          | some h => (runT' (isPropV 1000 h) a).map (·.1) == some true
          | none => true
        let bad12 := (w0 matches .proof) && !propHint
        tab := noteC tab s!"V10 unchecked root .val typed by the hint, not good at the checker's hint | {sk} | hint {if o.hg.1.isSome then "some" else "none"}{gS}"
          bad12 cls w (exs s!"{clip w0.pp 60} (hint {o.hg.1.map (clip ·.pp 60)})")
        let hintTyped11 := (w0 matches .proof) || w0.isTyValS || (match w0 with | .sealed _ => sk != "a sealed function" | _ => false)
        let good11 := match w0 with
          | .proof => propHint
          | .sealed _ => o.hg.1.isSome || sk == "a sealed type" || sk == "a sealed proof"
          | _ => true
        tab := noteC tab s!"V10a (report) as landed by the eleventh change: not good at the checker's hint | {sk} | hint {if o.hg.1.isSome then "some" else "none"}{gS}"
          (hintTyped11 && !good11) cls w (exs s!"{clip w0.pp 60} (hint {o.hg.1.map (clip ·.pp 60)})")
      -- lead92 (docs/31 D437): VK01 (GATING) `ValAgreeG`'s checker half. Where the agreement is owed (a checked run, or a
      -- value that is not `⋆`), the type returned is the form whose meaning the model half equates with the reference's
      -- own type of the value (`valT`), by kind: a constructor value its own parameters; a type value `Sort` of its sort,
      -- the sort 0 exactly at a proposition (V11's); a sealed program its own typing (`sealedType?`, never the hint: the
      -- reference types it by its own run); a closure its Π-type; a global its declaration's type; `S` of anything `Nat`;
      -- `⋆` and `⊥` the hint, a hint that is not deferred (`hintM` reads a deferred one off the Π, `tyS` off the value).
      -- A bare constructor value (no parameters written, some declared) is refused by `EmbOk`: counted apart (VK01b).
      if let some T := T? then
        let owed := o.own == some true || !(w0 matches .proof)
        let deferred (U : Value) : Bool := match U with | .sealed (.prim "⋄hint" (.val _ :: _)) => true | _ => false
        let bare : Bool := match w0 with
          | .ind ty _ _ [] _ => match a.inds.find? (·.name == ty) with | some d => !d.params.isEmpty | none => false
          | _ => false
        let vk : Option String := match w0 with
          | .ind ty _ _ ps _ => if T == .tInd ty ps then none else some "a constructor value not typed by its own parameters"
          | .sealed tt => if (runT' (sealedTypeQ 1000 tt) a).map (·.1) == some (some T) then none
              else some s!"a sealed program typed otherwise than by its own typing ({match runT' (sealedTypeQ 1000 tt) a with | some (some U, _) => clip U.pp 60 | some (none, _) => "none" | none => match runMachine (sealedTypeQ 1000 tt) a 200000 with
                | (.fail (.stuck _), _, _) => "stuck" | (.fail (.error m _), _, _) => s!"error: {clip m 120}"
                | (.exhausted m, _, _) => s!"exhausted: {clip m 60}" | _ => "?"})"
          | .clo cs (.fix _ hs ds c _ _) rd => if T == .tPi cs (.pi hs ds c) rd then none else some "a closure not typed by its Π-type"
          | .clo .. => some "a closure whose code is no fix"
          | .gfn g => if (runT' (lookupGlobal g) a).map (·.1.ty) == some T then none else some "a global not typed by its declaration"
          | .succ _ | .zero => if T == .tNat then none else some "a number not typed Nat"
          | .unit => if T == .tUnit then none else some "() not typed Unit"
          -- lead165 (ruling (V)): `ValInvG`'s type half is the FORCED hint (`forceHint`: a deferred hint's codomain at its
          -- arguments, any other hint itself), computed at the entry state
          | .proof | .bot => if (runT' (forceHint 1000 o.hg.1) a).map (·.1) == some (some T) && !deferred T then none
              else some "⋆ or ⊥ not typed by the forced hint"
          | u0 => if u0.isTyValS then
                match (runT' (sortOf 1000 u0) a).map (·.1), (runT' (isPropV 1000 u0) a).map (·.1) with
                | some l, some p => if T == .sort l && (l == 0) == p then none
                    else some "a type value not typed by Sort of its sort, or its sort 0 not exactly at a proposition"
                | _, _ => some "a type value whose sort or propositionhood the checker cannot read"
              else none
        -- lead165: VK01d (REPORT) `⋆`/`⊥` at a DEFERRED hint (lead164's (H) class: where `ValAgreeG` needs the hint's premise),
        -- OUTSIDE VK01's guard: a deferred hint is made only by an in-place call's UNCHECKED body run, where `⋆` is not owed
        if (w0 matches .proof | .bot) && (o.hg.1.map deferred == some true) then
          tab := noteC tab s!"VK01d (report) ⋆ or ⊥ at a deferred hint | {k} | {typedS}{gS}" false cls w ""
        if owed && !bare then
          -- RULING-92-1 (1): a REPORT row until the checker's repair (an unwanted unchecked `.val` returns no type) was
          -- merged; it failed at 4 covered runs (HashMapLookupTests.SlotGetMutRead, .SlotGetFind), where `ValInvG` was
          -- FALSE. GATING since lead94 (D179 merged: main 900da8327, through spine-mc14 dcb32fe9e)
          tab := noteC tab s!"VK01 ValAgreeG (checker half) and ValInvG (type half): the type returned is the kind's own form | {k} | {typedS}{gS}"
            vk.isSome cls w (exs s!"{vk.getD ""}: {clip w0.pp 60} : {clip T.pp 60} (hint {o.hg.1.map (clip ·.pp 60)}; wantTy {a.wantTy})")
        -- VK01c (report): an unchecked run whose context does not want the type (`wantHere` false) returns the hint
        -- untested (Machine.lean's `.val`: `if !want then return (v, hint)`), by kind
        if o.own == some false && !a.wantTy then
          tab := noteC tab s!"VK01c (report) an unwanted unchecked .val (wantTy false) not typed by its own typing | {k}{gS}" vk.isSome cls w
            (exs s!"{vk.getD ""}: {clip w0.pp 60} : {clip T.pp 60}")
        tab := noteC tab s!"VK01b (report) a bare constructor value at a .val (refused by EmbOk) | {typedS}{gS}" bare cls w
          (exs s!"{clip w0.pp 60} : {clip T.pp 60}")
      -- lead110: VK05 (REPORT) `⋆` at an UNCHECKED run, the class VK01's guard skips. NOT a test of `ValAgreeG`: there
      -- nothing is owed. `ValAgreeG` (and `EvalAtU`, `EvalAtO`, the untyped step's entry) assume `UcEntry K typed st`,
      -- which gives every unchecked run a boundary (`K.uc = some _`; RULING-65-UCENTRY), so `AgreeOwed K ⋆` fails there:
      -- PROVED, `UcEntry.not_owed_tok` (Steps/Form.lean). VK01's guard (`own = some true ∨ v ≠ ⋆`) IS `AgreeOwed` under
      -- `UcEntry` (`own = some true` iff `K.uc = none`). `K.uc` is the unchecked suffix's boundary, a model index, not the
      -- erasure depth: the record carries the erasure depth (`erasedDepth`, shown here), not `K.uc`, which `UcEntry` fixes.
      -- VK05: the class, by whether the run returns a type, and its erasure depth at entry. VK05h: where it returns one,
      -- the type is not the hint it was handed (`!=`, the sweep's `Value` equality, as VK01), or is a deferred hint: what
      -- the checker does there by reading (Machine.lean's `.val`: a wanted `⋆` is typed by its forced hint).
      if o.own == some false && (w0 matches .proof) then
        tab := noteC tab s!"VK05 (report) ⋆ at an unchecked run (not owed by ValAgreeG: UcEntry.not_owed_tok) | returns {if T?.isSome then "a type" else "none"} | erased depth {decide (a.erasedDepth > 0)} | wantTy {a.wantTy}{gS}"
          true cls w (exs s!"type {T?.map (clip ·.pp 60)} (hint {o.hg.1.map (clip ·.pp 60)})")
        if let some T := T? then
          let deferredH : Bool := match T with | .sealed (.prim "⋄hint" (.val _ :: _)) => true | _ => false
          tab := noteC tab s!"VK05h (report) ⋆ at an unchecked run returning a type: not the hint it was handed, or a deferred hint | erased depth {decide (a.erasedDepth > 0)}{gS}"
            (some T != o.hg.1 || deferredH) cls w (exs s!"{clip T.pp 60} (hint {o.hg.1.map (clip ·.pp 60)})")
      -- lead140: VK06 (REPORT) an embedded value that IS A BLOCK HEAD (`isBlockHeadV`, mirroring `Strict.BlockHeadV`): the
      -- class `stepVal_of3` excludes (the orchestrator's ruling, 19 December: `ValRefG` is false there, row 238), by run
      -- kind; is the class empty at type-checking runs?
      tab := noteC tab s!"VK06 (report) .val of a block head (outside stepVal_of3's class) | {typedS}{gS}" (isBlockHeadV w0) cls w
        (exs s!"{clip w0.pp 80}")
      -- VK02 (GATING) `ValRefG`'s checker half: at a CHECKED run the reference's test at the value can pass at the hint:
      -- `⋆` at no hint or a proposition's; a sealed program or a closure the checker can type. VK02b (report): the kinds a
      -- checked run meets.
      if o.own == some true then
        let propHint := match o.hg.1 with
          | some h => (runT' (isPropV 1000 h) a).map (·.1) == some true
          | none => true
        let bad2 := match w0 with
          | .proof => !propHint
          | .sealed tt => !((runT' (sealedTypeQ 1000 tt) a).map (·.1) matches some (some _))
          | .clo _ (.fix ..) _ => false
          | .clo .. => true
          | _ => false
        tab := noteC tab s!"VK02 ValRefG (checker half): a checked .val whose test the hint cannot pass | {k} | hint {if o.hg.1.isSome then "some" else "none"}{gS}"
          bad2 cls w (exs s!"{clip w0.pp 60} (hint {o.hg.1.map (clip ·.pp 60)})")
        tab := noteC tab s!"VK02b (report) the kinds a checked .val meets | {k}{gS}" true cls w (exs s!"{clip w0.pp 60}")
      -- VK04 (GATING; lead93, RULING-93-4) `CurRefUntypedG`: an embedded reference to the function under check (its global
      -- on the [Rec] stack) is never typed: a successful run of `.val (.gfn g)` returns no type while `g` is under check
      if let .gfn g := w0 then
        let underChk := a.recStack.any (·.fn == .gfn g)
        if underChk then
          tab := noteC tab s!"VK04 CurRefUntypedG (checker): an embedded reference to the function under check returns no type | {typedS}{gS}"
            T?.isSome cls w (exs s!"{g} : {T?.map (clip ·.pp 60)}")
      -- VK03 (report, the attack's coverage): the embedded value's kind, its run's mode, whether its context wants the
      -- type, and its parent
      tab := noteC tab s!"VK03 (report) an embedded value: kind | mode | wanted | parent | {k} | {typedS} | want {o.own == some true || a.wantTy} | {(o.caller.splitOn " ").headD ""}{gS}" true cls w (exs s!"{clip w0.pp 60}")
  -- lead92 (job 1, item 5, report): the tail matches' covered runs by the case each of their five untested facts
  -- governs: a projection scrutinee (`TailProjNatG`, `TailProjIndG`: parked), a match on a proof (`ProofMatchTailG`), a
  -- match the table reads as a proof (its arm: `ProofArmM`, `ProofArmIndM`), the rest
  if o.own.isNone && ex?.isSome then
    let caseOf (p : Place) (proofMatch : Bool) : String :=
      let proj := (runT' (projIn 1000 p) a).map (·.1.isSome) == some true
      let fl := (runT' (do let d ← withLive true (declOf 1000 false [] [] t); pure ((← preFlags t d).getD (false, false))) a).map (·.1.2) == some true
      if proj then "a projection scrutinee" else if proofMatch then "a match on a proof" else if fl then "read as a proof" else "other"
    match t with
    | .matchNat p _ _ => tab := noteC tab s!"TM00 (report) a tail match's case | matchNat | {caseOf p false}" true cls w (exs "")
    | .matchInd p ty arms =>
      let pm := (runT' (byTypeMatch ty arms) a).map (·.1) == some true
      tab := noteC tab s!"TM00 (report) a tail match's case | matchInd | {caseOf p pm}" true cls w (exs "")
    | _ => pure ()
  -- the census of embedded values (`.val w`) at evaluations
  if let (.val v, some _) := (t, o.own) then
    let T? := ex?.bind fun (fl, _) => fl.map (·.2)
    tab := noteC tab s!"VAL {valKind v T?} | {typedS} | {privS}{if modeR a then "" else " excluded-mode"}" true cls w (exs "")
  (tab, entryBad, exitBad)

/-! ### lead79: the named facts' checker sides, at the seams between a run and its sub-runs (docs/31 D401)

A run's recorded sub-runs (`OpenE.par`) cut it into SEAMS: from the run's entry to its first sub-run's entry, from one
sub-run's exit to the next one's entry, from the last sub-run's exit to the run's exit. Most mixed named facts have the
shape "from `Pre`/`Rel`/goodness at a seam's start, the same at its end"; their checker-side shadow is `Inv` at the
seam's END state with what is in flight (Y01 at an entry, Y05 at an exit), given `Inv` at its start. The rows are keyed
by the seam (the run's former and the sub-run's role), so one pass covers every fact of that shape; the facts' own
rows (F…) test what each fact concludes beyond `Inv` about the checker's state. -/

/-- A run the sweep gates on (as `testRun`'s `gate`): plain mode, successful, public or in a private copy whose first
run is unchecked. -/
def gateOf (o : OpenE) (ex? : Option (Option (Value × Option Value) × MState)) : Bool :=
  modeR o.st && ex?.isSome && (o.st.privateDepth == 0 || o.firstPrivOwn == some false)

/-- The role a sub-run plays in the run around it. -/
def roleIn (p c : OpenE) : String :=
  if c.st.privateDepth > p.st.privateDepth then s!"a private copy's first run ({former c.t})" else
  if c.st.depth > p.st.depth then s!"a run one call below ({former c.t}, {ownStr c.own})" else
  if p.own.isNone && c.own.isSome && p.t == c.t then "the tail check's own evaluation" else
  let tl := if c.own.isNone then " (tail)" else ""
  match p.t with
  | .letIn _ u w => if c.t == u then "rhs" else if c.t == w then s!"body{tl}" else s!"other ({former c.t})"
  | .seq u w => if c.t == u then "first" else if c.t == w then s!"second{tl}" else s!"other ({former c.t})"
  | .matchNat _ z s => if c.t == z then s!"arm Z{tl}" else if c.t == s then s!"arm S{tl}" else s!"other ({former c.t})"
  | .matchInd _ _ arms => if arms.any (·.2 == c.t) then s!"an arm{tl}" else s!"other ({former c.t})"
  | .call f as _ => if c.t == f then "head" else if as.contains c.t then "an argument" else s!"other ({former c.t})"
  | .succ u => if c.t == u then "argument" else s!"other ({former c.t})"
  | .ascribe t A => if c.t == t then "term" else if c.t == A then "type" else s!"other ({former c.t})"
  | .assign _ u => if c.t == u then "value" else s!"other ({former c.t})"
  | _ => s!"a sub-run ({former c.t})"

/-- The last binding of the top frame. -/
def topBind? (st : MState) : Option Binding :=
  match st.env[st.env.size - 1]? with
  | some fr => fr.binds[fr.binds.size - 1]?
  | none => none

def topBinds (st : MState) : Nat := match st.env[st.env.size - 1]? with | some fr => fr.binds.size | none => 0
def topTempsN (st : MState) : Nat := match st.env[st.env.size - 1]? with | some fr => fr.temps.size | none => 0

/-- lead92 (RO01): a `⊥` in a value's DATA: the value itself, a constructor's field, a successor's predecessor, a borrow's
or a mark's content (the model's `whole` reads those; a type's or a sealed program's `⊥` is no data). lead153: the
successor's clause, as the proof's `dataHole` (`S(⊥)`, a split on `S`'s leftover, is not whole). -/
def dataHole : Nat → Value → Bool
  | 0, _ => false
  | _ + 1, .bot => true
  | k + 1, .succ w => dataHole k w
  | k + 1, .ind _ _ _ _ fs => fs.any (dataHole k)
  | k + 1, .borrow _ c => dataHole k c
  | k + 1, .gloan _ c => dataHole k c
  | _ + 1, _ => false

/-- lead153 (ET01, report; row 43, `EtaTailG`): at an in-place refinement of the unknown `σ` by a match, the declaration
`scrutType` read off the scrutinee PLACE's type (`d`, `ps`) against the unknown's OWN recorded type (`absTy[σ]`): the
class (agree; the same declaration, other parameters; another declaration or no data type) and the detail. -/
def etaAgreeE (st : MState) (σ : Nat) (d : IndDecl) (ps : List Value) : String × String :=
  let own := st.absTy[σ]?
  let cls := match own with
    | some (.tInd n qs) => if n == d.name then (if qs == ps then "agree" else "the same declaration, other parameters")
        else "another declaration"
    | some _ => "the unknown's own type is no data type"
    | none => "no recorded type"
  (cls, s!"σ{σ}: own {own.map (clip ·.pp 80)}; place's {d.name} {clip (ps.map (·.pp)).toString 80}")

/-- `Kept` between two states (mode, frames, the top frame's readings, the [Rec] stack). -/
def keptE (a b : MState) : List String :=
  (if a.headEval != b.headEval || a.copying != b.copying || a.inPlace != b.inPlace || a.erasedDepth != b.erasedDepth then ["mode"] else []) ++
  (if a.env.size != b.env.size then [s!"frames {a.env.size}→{b.env.size}"] else []) ++
  (if topReadingsE a != topReadingsE b then ["top readings"] else []) ++
  (if !(a.recStack.length == b.recStack.length && (a.recStack.zip b.recStack).all fun (x, y) => recEq x y) then ["[Rec] stack"] else [])

def growsE (a b : MState) : Bool := a.absTy.size ≤ b.absTy.size && a.nextLoan ≤ b.nextLoan

/-- lead110: `CallFnG`'s two branches no row tested (OPEN row 149): a call that CLOSES OFF (CF01: at once, the head
under check or neutral, `callFn`'s `closesOff`, the branch `CallUnderCheckG` states; or after a stuck body, [App-close],
`CallEnterG`'s closed-off half) and a call of a PROOF-CLASS callee or a proof value (CF02: `callFn`'s `cls == 2` and
`fv == .proof` paths, `return (.proof, B)`). From the RECONSTRUCTED call point `stc` (the last sub-run's value `v` pushed
on `ps`, as CH01 and KO11) to the call's RECORDED exit `rb`, returning `(rv, rT?)`. The branch is read at `stc` in
`callFn`'s own order: `fv == .proof` or `fnClass` of the callee's type `2` (CF02) before `closesOff` (CF01).
GATING, each the conjuncts its statements make of the checker alone: `Kept stc st₁` (`CallFnG`, `CallUnderCheckG`,
`CallEnterG`'s closed-off half) read at the RUN's exit (`keptE stc rb`: `callFn`'s exit `st₁` is `rb` up to `Kern` and
`ModeEq`, `CallHeadArgsG`, both of which keep every field `keptE` reads); `v.KindOf T?` (`CallFnG`; F02's form); the
waiting temporaries below the call's own (`subTop (n+1)`) kept or ended (`korScan`: `TempsSame` of `CallUnderCheckG`
and `CallEnterG`'s closed-off half, in KO11/KO12's checker form; `CallFnG` concludes it as `TempsMeanBelow`, MIXED).
REPORT (no stated conjunct; the checker's paths by reading): CF01v the value a closed-off call returns (`closeCall`'s
sealed program, its generalisation `.abs` (C6), the borrow `g` of a borrow result, `()` at a `Unit` codomain; ALSO, by
`canonNeutral` (Finding G1: "returns its refined value if it is one"), the generalisation's REFINED value in the current
world, any value: seen at 42 covered runs of ArrayLemmas, `EqB` returning `false`) and a typed run returning a type; CF02v `⋆` and a typed run returning a type. CF00 (report) the branch at every call so read. -/
def cfRows (tab : Std.HashMap String CStat) (g : String) (n : Nat) (ps : MState) (v : Value) (T : Option Value)
    (own : Option Bool) (afterStuck : Bool) (rv : Value) (rT? : Option Value) (rb : MState) (flS cls w ex : String) :
    Std.HashMap String CStat := Id.run do
  let mut tab := tab
  let some (_, stc) := runT' (pushTemp v T "evalCall") ps | return tab
  let topN := ((stc.env[stc.env.size - 1]?).map (·.temps.size)).getD 0
  if topN < n + 1 then return tab
  let f0 := stc.env.size - 1
  let fT := (stc.globals.find? (·.name == g)).map (·.ty)
  let some ((fv, _), _) := runT' (callTemps f0 n) stc | return tab
  let closes : Bool := match fv with | .abs _ | .sealed _ => true | _ => stc.recStack.any (·.fn == fv)
  let clsQ : M Nat := do
    if fv == .proof then return 2
    let piTy ← funType 1000 fv fT
    let clsTy := (← funType? 1000 fv none).getD piTy
    fnClass 1000 clsTy
  let cls? := (runT' clsQ stc).map (·.1)
  let br := if cls? == some 2 then "CF02" else if closes then "CF01" else if afterStuck then "CF01s" else "none"
  let typedS := ownStr own
  tab := noteC tab s!"CF00 (report) the branch of callFn read at the call point | {br} | class {cls?} | closes at once {closes} | after a stuck body {afterStuck} | {typedS} | {flS}"
    true cls w s!"{ex}: {clip fv.pp 60} returned {clip rv.pp 60}"
  if br == "none" then return tab
  let P := profS stc
  let F := P.modify (P.length - 1) (· - (n + 1))
  let kd := keptE stc rb
  let kindBad := match rv, rT? with | .borrow .., some U => !(U matches .tRef _) | _, _ => false
  let (kb, _, _) := korScan F stc rb
  let id := if br == "CF02" then "CF02 CallFnG's proof-class branch" else "CF01 CallFnG's closed-off branch"
  let how := if br == "CF01s" then "after a stuck body" else if br == "CF01" then "at once" else s!"class {cls?}"
  tab := noteC tab s!"{id} (checker half): Kept from the call point to the exit, the kind, the waiting temporaries below the call's own kept or ended | {how} | {typedS} | {flS}"
    (!kd.isEmpty || kindBad || !kb.isEmpty) cls w s!"{ex}: kept {kd}, kind {kindBad}, temps {kb.take 2}; {clip rv.pp 60} : {rT?.map (clip ·.pp 60)}"
  let shapeBad := if br == "CF02" then !(rv matches .proof) else
    !(match rv with | .sealed _ | .abs _ | .borrow .. | .unit => true | _ => false)
  let tyBad := own == some true && rT?.isNone
  tab := noteC tab s!"{if br == "CF02" then "CF02v (report) a proof-class call's value not ⋆" else "CF01v (report) a closed-off call's value not sealed, generalised, a borrow or () (a refined generalisation, canonNeutral, or other)"}, or a typed run returning no type | {how} | {typedS} | {flS}"
    (shapeBad || tyBad) cls w s!"{ex}: {clip rv.pp 60} : {rT?.map (clip ·.pp 60)}"
  return tab

/-- `Inv`'s mirrors at a state (at the kernel): the clauses violated. -/
def invViolsE (st : MState) : List String :=
  let an := normE st
  invClauses.filterMap fun c => if ((c.check an).filter (invKind c)).isEmpty then none else some c.name


/-! ### lead79, batch 2: the two matches at a body's end, cut at their seams by re-running the checker's own functions
from the recorded entry (the access, the world's refinement, the generalisation, the join): the run is deterministic,
so each recomputed state is the one the checker reached (row M03b checks the join's against the recorded arm entry). -/

/-- The table's flags of `t` at `st` (`DecisionsFF.flagsD`: the erasure pre-pass at the state's scope). -/
def flagsAt (st : MState) (t : Term) : Option (Bool × Bool) :=
  (runT' (do let d ← withLive true (declOf 1000 false [] [] t); pure ((← preFlags t d).getD (false, false))) st).map (·.1)

/-- The table's moves at a join (`DecisionsFF.joinMovesD`), at the entry set `[]`. -/
def jdMovesAt (st : MState) (t : Term) : Option (List Place) :=
  (runT' (withLive true (jdMoves 1000 [] [] t [])) st).map (·.1)

/-- The checker side of a fragment fact "`Pre` at `a` ⟹ `Ext`, `Kept`, the tail flags, `Pre` at `b`": what fails. -/
def fragViols (inv : Bool) (a b : MState) : List String :=
  (if growsE a b then [] else ["counters shrink"]) ++ keptE a b ++
  (if a.tailNext != b.tailNext then ["tailNext"] else []) ++ (if a.tailDecl != b.tailDecl then ["tailDecl"] else []) ++
  (if inv then (invViolsE b).map ("Inv: " ++ ·) else [])

def dummyK : Value → Value → M Unit := fun _ _ => pure ()

/-- `JoinContInv` from `stX` (the continuation is not run, only `joinCont` itself), and the recomputed join state
against the recorded arm entries (`arms`: the entries of the tail checks one level below). -/
def joinTest (t : Term) (stX : MState) (arms : List MState) (where_ : String) (entered : Bool := true) : List (String × Bool × String) :=
  match runT' (joinCont 1000 t dummyK) stX with
  | none => []
  | some (_, stJ) =>
    let ok := kernEq stX stJ && stX.headEval == stJ.headEval && stX.copying == stJ.copying && stX.inPlace == stJ.inPlace &&
      stX.erasedDepth == stJ.erasedDepth && stX.tailNext == stJ.tailNext && stX.tailDecl == stJ.tailDecl && stX.typing == stJ.typing
    let diff (a : MState) : List String :=
      (if envSigE a.env != envSigE stJ.env then ["env"] else []) ++ (if a.absTy != stJ.absTy then [s!"absTy {a.absTy.size}/{stJ.absTy.size}"] else []) ++
      (if a.absDecl != stJ.absDecl then ["absDecl"] else []) ++ (if a.nextLoan != stJ.nextLoan then ["nextLoan"] else []) ++
      (if a.nextAbs != stJ.nextAbs then ["nextAbs"] else []) ++ (if a.refs != stJ.refs then ["refs"] else []) ++
      (if a.etaRefs != stJ.etaRefs then ["etaRefs"] else []) ++ (if a.goal != stJ.goal then ["goal"] else []) ++
      (if a.neutrals != stJ.neutrals then ["neutrals"] else []) ++ (if a.liveScope != stJ.liveScope then ["liveScope"] else [])
    [("M03 JoinContInv: the join keeps the kernel, the mode, the tail flags, the typing flag", !ok, where_),
     (if entered then "M03b (report) the recomputed join state's kernel is no recorded arm entry's (a world the checker entered)"
      else "M03c (report) a world whose arm has no recorded run DIRECTLY below this tail check (lead80: not 'never checked'; see M03d, M03e)", !arms.any (kernEq stJ ·),
       s!"{where_}; vs the arm entries: {arms.map diff}")]

/-- `Steps.entryOf` (Statements.lean), mirrored EXACTLY (lead91): the checker's entry set of a match, the places of the
top frame whose content is `⊥` (what the table's `blockCaps` reads as the places already moved). -/
def entryOfS (st : MState) : List Place :=
  match st.env.back? with
  | some fr => (List.range fr.binds.size).flatMap fun o =>
      botPlaces (fr.binds[fr.binds.size - 1 - o]!).val (.var o)
  | none => []

/-- lead83: `evalAt`'s prefix as a function of the entry state: the one-shot flags it reads and clears, the typing flag,
the reading (handed down or computed), before `evalCore` runs. -/
def coreEntryE (st : MState) (typed : Bool) (t : Term) : MState :=
  let d? := if !st.headEval && !(t matches .val _) then
      (match st.tailDecl with | some d => some d | none => declOfAt st t) else none
  { st with headEval := false, tailDecl := none, wantTy := false, wantHere := typed || st.wantTy,
            deferCallTy := false, deferHere := st.deferCallTy, callTyLater := none,
            tailNext := false, curTail := st.tailNext, curDecl := d?, typing := typed }

/-- `Place.Direct` (`Master.lean`): no positional projection. -/
def placeDirectE : Place → Bool
  | .var _ => true
  | .deref q => placeDirectE q
  | .field _ q => placeDirectE q
  | .proj _ _ => false

/-- lead108: the premises of `stepMatchTailSev_val` (`Steps/MasterMatchTail.lean`) at a recorded run, EXACTLY: unchecked
(`typed = false`), `.matchInd p ty arms` with `p` direct and `oneCtor Γ ty = false` (no declaration, or not exactly one
constructor), and at the core entry (`coreEntryE`) a frame, the tail flag set, `byTypeMatch` false (`NotByType`, read at
the entry as `blockClassAt` reads it), and (lead110) `CoreSimK`'s flags `(false, false)` (`flagsAt`). NOT premises (so not tested): the content after the access (an untyped run past
it is at a constructor value or fails) and the declared reading (the step has no premise on it). Each failing premise is
named in the list returned (empty = selected); TS00 and the map's " | tail class" read it. -/
def tailSevMissAt (st : MState) (t : Term) (own : Option Bool) : List String := Id.run do
  let .matchInd q ty arms := t | return ["not a match on constructors"]
  let stC := coreEntryE st false t
  let one := (st.inds.find? (fun (d : IndDecl) => d.name == ty)).any fun d => d.ctors.length == 1
  let mut out : List String := []
  if own != some false then out := out ++ [s!"not unchecked ({ownStr own})"]
  if !placeDirectE q then out := out ++ ["the place not direct"]
  if one then out := out ++ ["one constructor"]
  if !(0 < stC.env.size) then out := out ++ ["no frame"]
  if !stC.curTail then out := out ++ ["the tail flag clear"]
  if (runT' (byTypeMatch ty arms) stC).map (·.1) != some false then out := out ++ ["by type (or byTypeMatch fails)"]
  -- lead110: `CoreSimK`'s premise `K.D.flags (scopeOf s) t = (false, false)`, missing until now (one erased match on the
  -- suite of 16 December was selected without it)
  if flagsAt stC t != some (false, false) then out := out ++ ["the match's flags not (false, false)"]
  return out

/-- lead108: the class of `stepMatchTailSev_val` (`tailSevMissAt` empty). -/
def tailSevClassAt (st : MState) (t : Term) (own : Option Bool) : Bool := (tailSevMissAt st t own).isEmpty

/-- lead108: the premises of `stepMatchTailNat_val` (`Steps/MasterMatchTail.lean`) at a recorded run, EXACTLY: unchecked,
`.matchNat p z u` with `p` direct, and at the core entry a frame, the tail flag set and (lead110) the flags
`(false, false)`. Not premises: the content after
the access (an untyped run past it is at a numeral or fails) and the declared reading. The failing premises, by name. -/
def tailNatMissAt (st : MState) (t : Term) (own : Option Bool) : List String := Id.run do
  let .matchNat q _ _ := t | return ["not a match on a number"]
  let stC := coreEntryE st false t
  let mut out : List String := []
  if own != some false then out := out ++ [s!"not unchecked ({ownStr own})"]
  if !placeDirectE q then out := out ++ ["the place not direct"]
  if !(0 < stC.env.size) then out := out ++ ["no frame"]
  if !stC.curTail then out := out ++ ["the tail flag clear"]
  -- lead110: `CoreSimK`'s premise on the match's flags, as `tailSevMissAt`
  if flagsAt stC t != some (false, false) then out := out ++ ["the match's flags not (false, false)"]
  return out

/-- lead108: the class of `stepMatchTailNat_val` (`tailNatMissAt` empty). -/
def tailNatClassAt (st : MState) (t : Term) (own : Option Bool) : Bool := (tailNatMissAt st t own).isEmpty

/-- The facts of the two matches at a body's end, at one recorded tail check of a match (`own = none`), and the table's
facts at every match. -/
def matchMirror (inv : Bool) (o : OpenE) (armsX : List (Term × MState × Option MState)) : List (String × Bool × String) := Id.run do
  let st := o.st
  let arms := armsX.map (·.2.1)
  -- world `c`'s arm as written (to find its recorded run by its term, not its position: a world whose arm was never
  -- checked leaves no record, and positions would then name the next world's)
  let armTerm (c : Nat) : Option Term := match o.t with
    | .matchNat _ z s => if c == 0 then some z else if c == 1 then some s else none
    | .matchInd _ _ as => as[c]?.map (·.2)
    | _ => none
  -- world `c`'s base (`WorldBase`): the base itself at `c = 0`, else `exitWorld` from world `c - 1`'s recorded end
  let baseOf (b0 : MState) (c : Nat) : MState := if c == 0 then b0 else
    match (armTerm (c - 1)).bind fun a => armsX.find? (·.1 == a) with
    | some (_, _, some ex) => ((runT' (exitWorld ⟨b0⟩) ex).map (·.2)).getD b0
    | _ => b0
  let mut out : List (String × Bool × String) := []
  -- the table's facts, at every match (tail or not)
  match o.t with
  | .matchNat _ z s =>
    if let (some f, some fz, some fs) := (flagsAt st o.t, flagsAt st z, flagsAt st s) then
      out := out ++ [("M05 MatchFlagsT: the match's flags agree, and an unerased match has unerased arms",
        f.1 != f.2 || (!f.2 && (fz.2 || fs.2)), s!"{f} {fz} {fs}")]
      if f.2 then
        out := out ++ [("M06 ProofJoinG (part 1): an erased match's join moves nothing", (jdMovesAt st o.t).any (!·.isEmpty), "")]
  | .matchInd _ _ as =>
    if let some f := flagsAt st o.t then
      let fa := as.map fun (_, a) => flagsAt st a
      out := out ++ [("M15 MatchIndFlagsT: the match's flags agree, and an unerased match has unerased arms",
        f.1 != f.2 || (!f.2 && fa.any fun x => x.any (·.2)), s!"{f} {fa}")]
      if f.2 then
        out := out ++ [("M16 ProofJoinIndG (part 1): an erased match's join moves nothing", (jdMovesAt st o.t).any (!·.isEmpty), "")]
  | _ => pure ()
  if o.own.isSome then
    -- M11e, M12e (lead86, RULING-86-1, gating): the access's and the type's checker sides at a match NOT at tail (an
    -- evaluation), from the core's entry: `MatchIndTagG` and `ScrutTypeG` are reused as they stand by the match on a
    -- constructor value (`MatchOneStepG`); M11/M12 test them at tail checks only
    if let .matchInd p ty as := o.t then
      let st := coreEntryE o.st (o.own == some true) o.t
      if ((runT' (projIn 1000 p) st).bind (·.1)).isNone && (runT' (byTypeMatch ty as) st).map (·.1) == some false then
        if let some (_, stA) := runT' (do abstractMatchCheck p ty; accessPath 1000 p; accessNeutralHead 1000 p) st then
          let fv := fragViols inv st stA
          out := out ++ [("M11e MatchIndTagG (checker side) at a match not at tail: the data scrutinee's access", !fv.isEmpty, s!"{fv}")]
          if let some ((d, ps), stS) := runT' (scrutType 1000 p ty) stA then
            let fs := fragViols inv stA stS ++ (if envSigE stS.env == envSigE stA.env then [] else ["env changed"])
            out := out ++ [("M12e ScrutTypeG (checker side) at a match not at tail: the scrutinee's type", !fs.isEmpty, s!"{fs}")]
            -- M13e (lead91, job 2, gating): `EtaTailG`'s checker side at a match NOT at tail (M13 tests it at tail checks
            -- only): an unknown whose declaration (`scrutType`'s, the uniform form) has one constructor, refined in place
            if let some (.abs σ) := ((runT' (matchContent p) stS).map (·.1) : Option Value) then
              if d.ctors.length == 1 then
                let (ec, ed) := etaAgreeE stS σ d ps
                out := out ++ [(s!"ET01 (report) an in-place refinement of an unknown by a match: the place's declaration against the unknown's own type | {ec}", ec != "agree", ed)]
                if let some (_, stE) := runT' (etaInPlace 1000 σ d ps) stS then
                  let fe := fragViols inv stS stE
                  out := out ++ [("M13e EtaTailG (checker side) at a match not at tail: a one-constructor unknown refined in place",
                    !fe.isEmpty, s!"{fe}")]
          -- M04e (lead91, job 2, gating): `GenTailG`'s checker side at a match NOT at tail (M04 at tail checks only)
          if let some v := ((runT' (matchContent p) stA).map (·.1) : Option Value) then
            if (v matches .sealed _) || (v matches .loan _) then
              if let some (_, stG) := runT' (generalizeNeutral 1000 p v) stA then
                let fg := fragViols inv stA stG
                out := out ++ [("M04e GenTailG (checker side) at a match not at tail: the generalisation of a neutral scrutinee",
                  !fg.isEmpty, s!"{fg}")]
    -- M01u (lead108): `MatchTagUG`'s checker side at the class of `stepMatchTailNat_val` (`tailNatClassAt`: an untyped
    -- match on a number in tail position), from the core's entry: the UNTYPED access (no `natScrutinee`) keeps what a run
    -- keeps (`fragViols`: the counters grow, `Kept`, `tailNext`, `tailDecl`, `Inv`); M01b's goal report, and what the
    -- content is after the access (a numeral, or stuck: the fact's tag clauses speak of the numerals only)
    if let .matchNat p _ _ := o.t then
      if tailNatClassAt o.st o.t o.own then
        let st := coreEntryE o.st false o.t
        if let some (_, stA) := runT' (do accessPath 1000 p; accessNeutralHead 1000 p) st then
          let fv := fragViols inv st stA
          let cont : String := match ((runT' (matchContent p) stA).map (·.1) : Option Value) with
            | some .zero | some (.succ _) => "a numeral" | some (.abs _) => "an unknown (stuck)"
            | some (.sealed _) | some (.loan _) => "a neutral (stuck)" | some _ => "other" | none => "no content"
          out := out ++ [("M01u MatchTagUG (checker side) at an untyped tail match on a number: the access (no natScrutinee)",
              !fv.isEmpty, s!"{fv}; content {cont}"),
            ("M01ub (report) at M01u's runs: the access changes the goal syntactically", st.goal != stA.goal, ""),
            (s!"M01uc (report) at M01u's runs: the content after the access: {cont}", true, "")]
        else
          out := out ++ [("M01ur (report) at the class of stepMatchTailNat_val: the untyped access fails on re-run", true, "")]
    return out
  match o.t with
  | .matchNat p _ _ =>
    if ((runT' (projIn 1000 p) st).bind (·.1)).isSome then return out
    let some (_, stA) := runT' (do natScrutinee 1000 p; accessPath 1000 p; accessNeutralHead 1000 p) st | return out
    let fv := fragViols inv st stA
    out := out ++ [("M01 MatchTagG (checker side): the number scrutinee's access", !fv.isEmpty, s!"{fv}"),
      ("M01b (report) the access changes the goal syntactically", st.goal != stA.goal, "")]
    match ((runT' (matchContent p) stA).map (·.1) : Option Value) with
    | some .zero | some (.succ _) => out := out ++ joinTest o.t stA arms "known"
    | some (.abs σ) =>
      for c in [0, 1] do
        let rf : M Unit := if c == 0 then refine 1000 σ .zero else do
          let σ' ← freshAbsR 1000 .tNat; refine 1000 σ (.succ (.abs σ'))
        if let some (_, stW) := runT' rf (baseOf stA c) then
          let fw := fragViols inv (baseOf stA c) stW
          let (_, _, un) := oldEntries (baseOf stA c) stW
          out := out ++ [("M02 WorldRefineG (checker side): a number world's refinement", !fw.isEmpty, s!"world {c}: {fw}"),
            ("M02b WorldRefineG's EmbTyped conjunct's shadow: a new unknown an old entry names, unreferenced", !un.isEmpty, s!"{un}")]
          out := out ++ joinTest o.t stW arms s!"world {c}" ((armTerm c).any fun a => armsX.any (·.1 == a))
    | some v@(.sealed _) | some v@(.loan _) =>
      if let some (_, stG) := runT' (generalizeNeutral 1000 p v) stA then
        let fg := fragViols inv stA stG
        let (_, _, un) := oldEntries stA stG
        out := out ++ [("M04 GenTailG (checker side): the generalisation of a neutral scrutinee", !fg.isEmpty, s!"{fg}"),
          ("M04b KeepsTyped (generalizeNeutral)'s shadow: a new unknown an old entry names, unreferenced", !un.isEmpty, s!"{un}")]
    | _ => pure ()
  | .matchInd p ty as =>
    if ((runT' (projIn 1000 p) st).bind (·.1)).isSome then return out
    if (runT' (byTypeMatch ty as) st).map (·.1) != some false then return out
    let some (_, stA) := runT' (do abstractMatchCheck p ty; accessPath 1000 p; accessNeutralHead 1000 p) st | return out
    let fv := fragViols inv st stA
    out := out ++ [("M11 MatchIndTagG (checker side): the data scrutinee's access", !fv.isEmpty, s!"{fv}"),
      ("M11b (report) the access changes the goal syntactically", st.goal != stA.goal, "")]
    -- lead121 (M11t, GATING): the restated `MatchIndTagG`'s added premise, a checker Boolean: the checker's content of the
    -- place after the access (`ckContent`, `content?`) is not the token through its wrappers (`tokThru`); its consumers
    -- supply it from the dispatch at a SUCCESSFUL match, so a violation counts at a covered (successful) run only
    let cA := ((runT' (content? p) stA).bind (·.1) : Option Value)
    out := out ++ [("M11t MatchIndTagG's premise: the content after the access is not the token through its wrappers",
      cA.any tokThruS, s!"content {cA.map (clip ·.pp 60)}")]
    match ((runT' (matchContent p) stA).map (·.1) : Option Value) with
    | some (.ind _ _ _ _ _) | some (.abs _) =>
      let some ((d, ps), stS) := runT' (scrutType 1000 p ty) stA | return out
      let fs := fragViols inv stA stS ++ (if envSigE stS.env == envSigE stA.env then [] else ["env changed"])
      out := out ++ [("M12 ScrutTypeG (checker side): the scrutinee's type", !fs.isEmpty, s!"{fs}")]
      match ((runT' (matchContent p) stS).map (·.1) : Option Value) with
      | some (.ind ..) => if d.ctors.length > 1 then out := out ++ joinTest o.t stS arms "known"
      | some (.abs σ) =>
        if d.ctors.length == 1 then
          let (ec, ed) := etaAgreeE stS σ d ps
          out := out ++ [(s!"ET01 (report) an in-place refinement of an unknown by a match: the place's declaration against the unknown's own type | {ec}", ec != "agree", ed)]
          if let some (_, stE) := runT' (etaInPlace 1000 σ d ps) stS then
            let fe := fragViols inv stS stE
            let (_, _, un) := oldEntries stS stE
            out := out ++ [("M13 EtaTailG (checker side): a one-constructor unknown refined in place", !fe.isEmpty, s!"{fe}"),
              ("M13b KeepsTyped (etaInPlace)'s shadow: a new unknown an old entry names, unreferenced", !un.isEmpty, s!"{un}")]
        else
          for c in List.range d.ctors.length do
            if let some (_, stW) := runT' (do let r ← ctorRefinement 1000 d ps c; refine 1000 σ r) (baseOf stS c) then
              let fw := fragViols inv (baseOf stS c) stW
              let (_, _, un) := oldEntries (baseOf stS c) stW
              out := out ++ [("M14 WorldRefineIndG (checker side): a data world's refinement", !fw.isEmpty, s!"world {c}: {fw}"),
                ("M14b WorldRefineIndG's EmbTyped conjunct's shadow: a new unknown an old entry names, unreferenced", !un.isEmpty, s!"{un}")]
              out := out ++ joinTest o.t stW arms s!"world {c}" ((armTerm c).any fun a => armsX.any (·.1 == a))
      | _ => pure ()
    | some v@(.sealed _) | some v@(.loan _) =>
      if let some (_, stG) := runT' (generalizeNeutral 1000 p v) stA then
        let fg := fragViols inv stA stG
        let (_, _, un) := oldEntries stA stG
        out := out ++ [("M04 GenTailG (checker side): the generalisation of a neutral scrutinee", !fg.isEmpty, s!"{fg}"),
          ("M04b KeepsTyped (generalizeNeutral)'s shadow: a new unknown an old entry names, unreferenced", !un.isEmpty, s!"{un}")]
    | _ => pure ()
  | _ => pure ()
  out

/-- `MasterCtor.ctorHead` (lead81, RULING-81-L1): `evalCtor`'s lines before the field loop, re-run from a recorded entry. -/
def ctorHeadE (fuel : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term)
    (hint : Option Value) : M (IndDecl × Array (Option Value) × Array Value) := do
  let d ← lookupInd ty
  if d.declaring then err (d.declaringMsg s!"the constructor {h.name}")
  if d.abstract && (← atRuntime) then err "abstract at runtime"
  let some (_, fields) := d.ctors[c]? | err s!"{ty} has no constructor {c}"
  if fields.length != as.length then err "arity"
  let np := d.params.length
  if !pts.isEmpty && pts.length != np then err "params"
  let (evs, etys) ← evalParams fuel ty pts typed
  if typed && !pts.isEmpty then checkParams fuel d ty evs etys
  let hint ← if pts.isEmpty then forceHint fuel hint else pure hint
  let sol : Array (Option Value) := if !pts.isEmpty then evs.map some else match hint with
    | some (.tInd m ps) => if m == ty && ps.length == np then (ps.map some).toArray else Array.replicate np none
    | _ => Array.replicate np none
  pure (d, sol, evs)

/-- `MasterCtor.ctorHintRun`. -/
def ctorHintRunE (fuel : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat)
    (earlier : List Value) (a : Term) : M (Option Value) := do
  if ← argTakesHint fuel typed false a then fieldTypeAt fuel d sol c i earlier else pure none

/-- `MasterCtor.ctorSolStep`. -/
def ctorSolStepE (fuel : Nat) (np : Nat) (FT : Term) (T : Option Value) (sol : Array (Option Value)) :
    M (Array (Option Value)) := do
  if let some T := T then
    if sol.any (·.isNone) then
      return unifyParams np (← inferFrom fuel FT) T sol
  pure sol

/-- lead83: the borrow's type part, `evalCore`'s `.borrow` clause up to `borrowPlace` (the type, D66's tests, [Repack]). -/
def borTyPartE (n : Nat) (typed want : Bool) (p : Place) : M (Option Value) := do
  let T ← if typed then some <$> placeType n p else if want then placeType? n p else pure none
  if typed then if let some T := T then
    if T.typeHasRef then err "borrow of a borrow-typed place"
    if !(← isBorrowable n T) then err "D66"
    repackAt n p T "borrowed whole"
  pure T

/-- lead83: `borrowPlace` after its access: the content, its tests, the fresh label, the loan written. -/
def borLendE (p : Place) : M Value := do
  let v ← content p
  match v with
  | .bot => err "borrowing ⊥"
  | .borrow _ _ => err "a borrow of a borrow"
  | _ =>
    if v.hasHole then err "partly moved"
    logEffect p "borrows"
    let l ← freshLoan
    setPlace p (.loan l)
    pure (.borrow l v)

/-- lead83 (RULING-83-1 (b), `OpenWriteFoldG`): at a state, `openWrite (n + 1) p` against the invalidation decision
`invalidated n p` (read as the table reads it, `withLive true`) followed by the loop over its answer
(`openWriteFold n`). `none` where `openWrite` fails (the fact says nothing there); else whether the two end alike (the
whole kernel and Omega), the answer's length, and whether `openWrite` changed Omega. -/
def owAgreeE (n : Nat) (p : Place) (st : MState) : Option (Bool × Nat × Bool) :=
  match runT' (openWrite (n + 1) p) st with
  | none => none
  | some (_, sa) =>
    let xs := (runT' (withLive true (invalidated n p)) st).map (·.1)
    let ok := match xs with
      | some xs => match runT' (openWriteFold n xs) st with
        | some (_, sb) => kernEq sa sb && sa.liveScope == st.liveScope
        | none => false
      | none => false
    some (ok, (xs.map (·.length)).getD 0, envSigE sa.env != envSigE st.env)

/-- lead83: the live labels reached at position `pos` and path `steps`: by a site on the path strictly above the place
(`path`), or by `dataHit` (on the path, at the place or inside its content). -/
def reachedE (env : Env) (pos : Pos) (steps : List Step) (pathOnly : Bool) : List Nat :=
  ((liveSites env).filterMap fun (l, x) =>
    let hit := if pathOnly then (pathKey x.path).isPrefixOf (pathKey steps) && x.path.length < steps.length
      else (pathKey x.path).isPrefixOf (pathKey steps) || (pathKey steps).isPrefixOf (pathKey x.path)
    if x.pos == pos && hit then some l else none).eraseDups

/-- lead83: the live labels reached INSIDE a place's content (a site at it or below). -/
def reachedInsideE (env : Env) (pos : Pos) (steps : List Step) : List Nat :=
  ((liveSites env).filterMap fun (l, x) =>
    if x.pos == pos && (pathKey steps).isPrefixOf (pathKey x.path) then some l else none).eraseDups

/-- lead83, `OpenStepG`'s checker-side leans (rows BO01 to BO03), at a state `openWrite (n + 1) p` runs from: for each place
of the decision's answer that exists, (BO01) no live label reached on its path above it; (BO02) a proof field's content
holds no loan and no mark; (BO03) after `openWrite` it holds `⊥`, and the labels `openWrite` ended are exactly those
reached inside the existing leaves at the start. `none` where `openWrite` or the decision fails. -/
def openLeansE (n : Nat) (p : Place) (st : MState) : Option (Bool × Bool × Bool × Nat) := do  -- the count + 1000 where BO04
  let (xs, _) ← runT' (withLive true (invalidated n p)) st
  let (_, sO) ← runT' (openWrite (n + 1) p) st
  let pos ← (runT' (varPos p.steps.1) st).map (·.1)
  let ex := xs.filter fun (q, _, _) => ((runT' (content? q) st).bind (·.1)).isSome
  let o1 := ex.all fun (q, _, _) => (reachedE st.env pos q.steps.2 true).isEmpty
  let o2 := ex.all fun (q, leaf, _) => leaf || match (runT' (content? q) st).bind (·.1) with
    | some v => v.loans.isEmpty | none => true
  let botAfter := ex.all fun (q, _, _) => ((runT' (content? q) sO).bind (·.1)) == some .bot
  let ended := (liveLabels st.env).filter (!(liveLabels sO.env).contains ·)
  let expect := (ex.filter (·.2.1)).flatMap (fun (q, _, _) => reachedInsideE st.env pos q.steps.2) |>.eraseDups
  let o3 := botAfter && ended.all expect.contains && expect.all ended.contains
  -- BO04 (report): an existing invalidated place reached through `*` whose constructor's declaration has more than one
  -- constructor (where the reference's write of `moved` may not be defined at every typed future)
  let multi := ex.any fun (q, _, g) => q.steps.2.any (· matches .deref) &&
    match st.inds.find? (·.name == g.ty) with | some d => d.ctors.length > 1 | none => false
  pure (o1, o2, o3, if multi then 1000 + ex.length else ex.length)

/-- lead83: a value typed by its content (a constructor value of a declaration, or what may stand anywhere: `⊥`, an
unknown, a sealed program, a loan, a mark over one). -/
def selfDescE : Value → Bool
  | .ind .. | .bot | .abs _ | .sealed _ | .loan _ => true
  | .gloan _ w => selfDescE w
  | _ => false

/-- lead83, RULING-83-3, `LentOkG`'s lean (D112's coverage, checker side; row LK01): after `openWrite (n + 1) p` from
`st`, every sibling (of a field step of `p` through an index field) whose declared type mentions that index and that the
decision did not invalidate holds a value typed by its content (`selfDescE`). `none` where a run fails; else whether it
holds and how many such siblings exist. -/
def coverE (n : Nat) (p : Place) (st : MState) : Option (Bool × Nat) := do
  let (xs, _) ← runT' (withLive true (invalidated n p)) st
  let (_, sO) ← runT' (openWrite (n + 1) p) st
  let sibs : List Place := p.fieldPrefixes.flatMap fun (q, g) =>
    match st.inds.find? (·.name == g.ty) with
    | some d => if !(d.indexFields g.ctor).contains g.idx then [] else
        (((d.ctors[g.ctor]?.map (·.2)).getD []).zipIdx).filterMap fun ((fname, FT), j) =>
          if j != g.idx && (d.fieldRefs g.ctor FT).contains g.idx then some (Place.field ⟨g.ty, g.ctor, j, fname⟩ q) else none
    | none => []
  let rest := sibs.filter fun q => !xs.any (·.1 == q)
  let ok := rest.all fun q => match (runT' (content? q) sO).bind (·.1) with
    | some v => selfDescE v | none => true
  pure (ok, rest.length)

/-- lead83: the places a term borrows or writes, anywhere in it (to a bounded depth). -/
def writePlacesE : Nat → Term → List Place
  | 0, _ => []
  | n + 1, t => (match t with | .borrow q | .assign q _ => [q] | _ => []) ++ t.children.flatMap (writePlacesE n)

/-- lead83: the shape of a place's path. -/
def pathShapeE (ss : List Step) : String :=
  if ss.isEmpty then "root" else if ss == [.deref] then "*root"
  else if ss.all (· matches .deref) then "derefs only"
  else if ss.any (· matches .deref) then "fields and derefs" else "fields only"

/-- lead84: `Quiet a b` (Steps/FormMachine.lean) as a Boolean: the kernel kept but the counters, which grow, and the unknowns'
types, which only extend. -/
def quietE (a b : MState) : Bool :=
  envSigE a.env == envSigE b.env && a.globals.length == b.globals.length && a.inds.length == b.inds.length &&
  a.refs == b.refs && a.etaRefs == b.etaRefs && a.goal == b.goal && a.neutrals == b.neutrals &&
  a.liveScope == b.liveScope && decide (a.nextLoan ≤ b.nextLoan) && decide (a.absTy.size ≤ b.absTy.size) &&
  (List.range a.absTy.size).all (fun i => a.absTy[i]? == b.absTy[i]?) &&
  a.recStack.length == b.recStack.length && (a.recStack.zip b.recStack).all fun (x, y) => recEq x y

/-- lead84: the kernel's fields that differ between two states (for the reports). -/
def kernDiffE (a b : MState) : List String :=
  (if envSigE a.env != envSigE b.env then ["env"] else []) ++ (if a.nextLoan != b.nextLoan then ["nextLoan"] else []) ++
  (if a.nextAbs != b.nextAbs then ["nextAbs"] else []) ++ (if a.absTy != b.absTy then ["absTy"] else []) ++
  (if a.absDecl != b.absDecl then ["absDecl"] else []) ++ (if a.refs != b.refs then ["refs"] else []) ++
  (if a.etaRefs != b.etaRefs then ["etaRefs"] else []) ++ (if a.goal != b.goal then ["goal"] else []) ++
  (if a.neutrals != b.neutrals then ["neutrals"] else []) ++ (if a.liveScope != b.liveScope then ["liveScope"] else [])

/-- lead84, task 1 (a): the write's prefix, `evalCore`'s `.assign` clause up to the value's run: `lentProofAssign`
(typed; `some` = the whole write was that branch), the hint, `Tp0`, the strong update's decision, `storable`, `Td0`. -/
def asgPrefixE (n : Nat) (typed : Bool) (p : Place) (u : Term) :
    M (Option (Value × Option Value) × Option Value × Option Value × Bool × Bool × Option Value) := do
  if typed then
    if let some r ← lentProofAssign n p u then return (some r, none, none, false, false, none)
  let hint ← if (u matches .ctor .. | .val _) && (typed || (← readsHint n false false u)) then placeType? n p
    else pure none
  let Tp0 ← if typed then placeType? n p else pure none
  let strong ← if typed then strongUpdate p else pure false
  let storable ← if strong then pure (strongStorable (← withLive true (declOf n false [] [] u))) else pure false
  let Td0 ← if strong && !storable then some <$> fieldDeclType n p else pure none
  pure (none, hint, Tp0, strong, storable, Td0)

/-- lead84: the write's check after the push (typed, not a storable strong update): `lentLeafCheck`, else `expectTy`
against `Td0`, `Tp0` or the place's type. `true` where `lentLeafCheck` took the write. -/
def asgCheckE (n : Nat) (typed strong storable : Bool) (p : Place) (Tv Tp0 Td0 : Option Value) : M Bool := do
  if typed && !(strong && storable) then
    if ← lentLeafCheck n p Tv then return true
    expectTy n "the assigned value" Tv (← match Td0, Tp0 with
      | some T, _ | none, some T => pure T
      | none, none => placeType n p)
  pure false

/-- lead84: `assignPlace` after its access: the old content, its tests, the old borrow's end, the pop, the write. Returns
the old content and the value popped. -/
def asgTailE (n : Nat) (p : Place) : M (Value × Value) := do
  let old ← content p
  unsizedCheck p old "assigned"
  if old.borrowBelowRoot then err "INTERNAL borrow below root"
  match old with
  | .borrow l _ =>
    let o := (← get).obsFrame
    modify fun s => { s with obsFrame := none }
    endBorrow n l
    modify fun s => { s with obsFrame := o }
  | _ =>
    if !(liveLoansIn (← get).env old).isEmpty then err "[Drop] overwritten while borrowed"
  let v' ← popTemp
  logEffect p "assigns"
  setPlace p v'
  pure (old, v')

/-- lead84: a value's kind, for the write's classes. -/
def asgKindE : Value → String
  | .borrow .. => "borrow" | .bot => "⊥" | .zero | .succ _ => "number" | .ind .. => "ctor" | .abs _ => "unknown"
  | .sealed _ => "sealed" | .loan _ => "loan" | .gloan .. => "marked" | .proof => "proof" | .unit => "unit"
  | _ => "other"

/-- lead84: the place written is an index field (a field some sibling's declared type reads). -/
def asgIndexE (st : MState) : Place → Bool
  | .field g _ => match st.inds.find? (·.name == g.ty) with
    | some d => (d.indexFields g.ctor).contains g.idx
    | none => false
  | _ => false

/-- A place with a positional step: a projection the checker runs as a one-constructor match (`projIn` some), or only a
number's `.0` (its predecessor). -/
def projKindE (st : MState) (q : Place) : String :=
  match runT' (projIn 1000 q) st with
  | some (some _, _) => "projection"
  | _ => "number .0"

/-- lead86: the case the match on an inductive NOT at tail splits on (MI00's path, re-run at the core's entry): one
constructor or several, and the scrutinee's path ([Proj], by type, else the content after the access). -/
def matchSubE (st : MState) (typed : Bool) (t : Term) (mq : Place) (mty : String) (marms : List (Hint × Term)) : String :=
  let stC := coreEntryE st typed t
  let nC := match st.inds.find? (·.name == mty) with
    | some d => if d.ctors.length == 1 then "one ctor" else "several" | none => "no decl"
  let probe : M String := do
    if (← projIn 1000 mq).isSome then return "[Proj] scrutinee"
    if ← byTypeMatch mty marms then return "by type (a proof)"
    accessPath 1000 mq
    accessNeutralHead 1000 mq
    let v ← matchContent mq
    match v with
    | .ind .. =>
      -- lead86: at several constructors, the declared type a borrow or not and the join's list empty or not
      if nC == "several" then
        if typed then discard (scrutType 1000 mq mty)
        -- merge1 (R8, D183): the probe ran `blockEntry` here before the declared reading (deleted with the entry)
        let dd ← withLive true (declOf 1000 false [] [] t)
        let (drops, _) ← staticJoin 1000 t
        return s!"a constructor value | {if dd matches .ref _ then "declared ref" else "declared other"} | {if drops.isEmpty then "join empty" else "join drops"}"
      return "a constructor value"
    | .abs _ => return (if typed then "an unknown (η or split)" else "an unknown (stuck)")
    | .sealed _ | .loan _ => return (if typed then "a neutral (generalised)" else "a neutral (stuck)")
    | _ => return "other"
  let path := match runT' probe stC with | some (x, _) => x | none => "the probe fails"
  s!"{nC} | {path}"

/-- lead106: the class of `stepBlockMatchInd`/`stepBlockMatchNat` (`BlockClass`, `Steps/MasterBlock.lean`) at a recorded
run (entry `st`, term `t`, flag `own`), read at its core entry (`coreEntryE`): unchecked, a direct scrutinee, in a frame,
not at tail, the declared reading not a proof, the known path (several constructors, `byTypeMatch` false and
`matchContent` a constructor value; or a numeral). The map's class (`mapCls`, " | block class") and BK00-BK02 select it. -/
def blockClassAt (st : MState) (t : Term) (own : Option Bool) : Bool := Id.run do
  if own != some false then return false
  let (q, several?) : Option Place × Bool := match t with
    | .matchInd q ty _ => (some q, (st.inds.find? (fun (d : IndDecl) => d.name == ty)).any fun d => d.ctors.length ≥ 2)
    | .matchNat q _ _ => (some q, true)
    | _ => (none, false)
  let some q := q | return false
  if !placeDirectE q || !several? then return false
  let stC := coreEntryE st false t
  if !(0 < stC.env.size && !stC.curTail && stC.curDecl.map (fun (d : DeclInfo) => d.isProof) != some true) then return false
  return match t with
    | .matchInd _ ty arms => (runT' (byTypeMatch ty arms) stC).map (·.1) == some false &&
      (match runT' (matchContent q) stC with | some (.ind .., _) => true | _ => false)
    | _ => match runT' (matchContent q) stC with | some (.zero, _) | some (.succ _, _) => true | _ => false

/-- lead125: the class of `stepAssign_plain` (`NotLentProof` at `evalCore`'s entry, `coreEntryE`): a write through a
direct place, its run's flag recorded, NOT the `lentProofAssign` class: untyped (the entry's `typing` false), or typed
with the prefix run from the entry returning no write (`asgPrefixE`'s first component `none`, as WA01 reads it). A
prefix that fails is NOT tagged (no credit). -/
def asgPlainClassAt (st : MState) (t : Term) (own : Option Bool) : Bool :=
  match t, own with
  | .assign ap u, some typed =>
    placeDirectE ap && (!typed ||
      match runT' (asgPrefixE 1000 typed ap u) (coreEntryE st typed t) with
      | some ((none, _, _, _, _, _), _) => true
      | _ => false)
  | _, _ => false

/-- The map (lead81, task 2): a run's former and the case its step's derivation splits on: the table's reading at the
start erased or not (`declOf … |>.isProof`, the derivations' `isProof = false`), checked or not, and by former the
place's shape, the call's head, the `let`'s right-hand side. -/
def mapCls (st : MState) (t : Term) (own : Option Bool) (hint : Option Value := none) : String :=
  let er := match declOfAt st t with
    | some d => if d.isProof then "erased" else "unerased"
    | none => "no reading"
  let sub := match t with
    -- lead85 (RULING-85-8): a number's `.0` (its predecessor; no [Proj], `projIn` none) apart from a projection
    | .place q => if placeDirectE q then (match q with | .var _ => "direct var" | _ => "direct below a var") else projKindE st q
    | .borrow q => if placeDirectE q then "direct" else projKindE st q
    | .assign q _ => if placeDirectE q then "direct" else projKindE st q
    | .call (.const _) _ _ => "head global" | .call (.place _) _ _ => "head place" | .call .. => "head other"
    | .letIn _ (.call ..) _ => "rhs call" | .letIn .. => "rhs other"
    -- lead86: the match not at tail by its derivation's case (`stepMatchOne_val`: one constructor, a constructor value)
    | .matchInd mq mty marms => if own.isNone then "" else matchSubE st (own == some true) t mq mty marms
    | _ => ""
  -- lead106: the class of `stepBlockMatchInd`/`stepBlockMatchNat` (`blockClassAt`), which the map credits
  let blk := if blockClassAt st t own then " | block class" else ""
  -- lead108: the class of `stepMatchTailSev_val` (`tailSevClassAt`) or `stepMatchTailNat_val` (`tailNatClassAt`), which
  -- the map credits
  let tl := if tailSevClassAt st t own || tailNatClassAt st t own then " | tail class" else ""
  -- lead125: the class of `stepAssign_plain` (`asgPlainClassAt`), which the map credits; the rest of the direct writes
  -- (the `lentProofAssign` class) keep `stepAssign_direct`
  let ap := if asgPlainClassAt st t own then " | assign plain class" else ""
  -- lead140: an embedded block head, outside `stepVal_of3`'s class (the map excludes it from that step)
  let vbh := match t with | .val w => if isBlockHeadV w then " | val block head" else "" | _ => ""
  -- lead170 (the orchestrator's ruling (1), 23 December): `⋆` or `⊥` at a DEFERRED hint (`ValDeferredHole`, the shape
  -- `deferredHint?` and row VK01d read), outside both embedded-value steps' class (the map excludes it from them)
  let vdh := match t, hint with
    | .val .proof, some (.sealed (.prim "⋄hint" (.val _ :: _))) | .val .bot, some (.sealed (.prim "⋄hint" (.val _ :: _))) =>
      " | val deferred hole"
    | _, _ => ""
  s!"{former t} | {ownStr own} | {er}{if sub.isEmpty then "" else " | " ++ sub}{blk}{tl}{ap}{vbh}{vdh}"

/-! ### lead85, job 1 (a): the hint at an unchecked run (rows HO00 to HO02)

The proposal (`EvalAt` with the reference's hint `H` an argument, tied to the checker's `hint` except at an unchecked run
handed none at a form the reference hints (`Term.hintOpen`), where any `H` at which the reference succeeds). Its runnable
half, at every unchecked sub-run handed NO hint where the parent's reference hands a type `H` (mirrored by the hint the
TYPED checker hands there, D119): the reference's own test at `H` (`⋆`: `H` a proposition; `strictVal`'s `ValGood`, as
V10's shadow) and the conclusion's type agreement at `H` (`StrAgree T r.2`: where the reference types the value BY the
hint, `⋆`, `⊥`, a bare constructor value of a declaration with parameters, its type is `H`, so a type the checker returns
must be `H`). The reference itself is not runnable: the meanings are not tested. -/

/-- The hinted sub-term's kind, for the rows' classes. -/
def hoKind (st : MState) : Term → String
  | .val .proof => "⋆" | .val (.sealed _) => "a sealed program" | .val .bot => "⊥"
  | .val (.ind ty _ _ [] _) => match st.inds.find? (·.name == ty) with
    | some d => if d.params.isEmpty then "a constructor value" else "a bare constructor value with parameters"
    | none => "a constructor value"
  | .val v => if v.isTyValS then "a type value" else "another value"
  | .prim n _ => n
  | .ctor _ _ _ ps _ => if ps.isEmpty then "a bare constructor" else "a constructor, parameters written"
  | t => former t

/-- A value the reference types BY the hint (`Run.lean`'s `.val` clause: `⋆`, `⊥`, a bare constructor value of a
declaration with parameters, its record read off the hint). -/
def hoByHint (st : MState) : Value → Bool
  | .proof | .bot => true
  | .ind ty _ _ [] _ => match st.inds.find? (·.name == ty) with
    | some d => !d.params.isEmpty
    | none => false
  | _ => false

/-- `Term.hintOpen` (`Steps/Master.lean`, D427), with the state's declarations for the context's. -/
def hoOpen (st : MState) : Term → Bool
  | .ctor ty _ _ ps _ => !ps.isEmpty || (match st.inds.find? (·.name == ty) with | some d => d.params.isEmpty | none => true)
  | .val _ => true
  | .prim n _ => n == "rewrite" || n == "rewriteR" || n == "hole"
  | _ => false

/-- HO00 to HO02, HO05 at one unchecked sub-run `a` handed no hint, whose run returned type `T?`, where the parent's
reference hands `H?` (the typed checker's hint there; `none`: the reference hands none too). -/
def hoTest (tab0 : Std.HashMap String CStat) (cls w ex role : String) (st : MState) (a : Term) (T? : Option Value)
    (H? : Option Value) : Std.HashMap String CStat := Id.run do
  let mut tab := tab0
  let k := hoKind st a
  tab := noteC tab "HO00 (report) an unchecked sub-run handed no hint where the reference hands one: role, form, type returned, the reference's hint mirrored" true
    s!"{role} | {k} | type returned {T?.isSome} | H {if H?.isSome then "mirrored" else "not mirrored"}" w ex
  -- HO05 (gating; the checker side of the restated `CtorHintG` and `AssignHintG`, and of `argTakesHint_open`, PROVED for
  -- `S`'s argument): where the checker hands no hint and the reference a type, the form is open (`Term.hintOpen`)
  tab := noteC tab "HO05 the hint at an unchecked run: the checker hands no hint where the reference hands a type only at an open form"
    (H?.isSome && !hoOpen st a) cls w (ex ++ s!" | {role} | {k}")
  if let some H := H? then
    let propH := (runT' (isPropV 1000 H) st).map (·.1) == some true
    let testBad := (a matches .val .proof) && !propH
    let agreeBad := match a, T? with
      | .val v, some T => hoByHint st v && T != H
      | _, _ => false
    tab := noteC tab "HO01 the hint at an unchecked run (job 1): where the checker hands none and the reference H, the reference's test at H passes (⋆: H a proposition) and a type returned agrees with H where the reference types by the hint"
      (testBad || agreeBad) cls w (ex ++ s!" | {role} | {k} | H {clip H.pp 60} | returned {T?.map (clip ·.pp 60)} | test {!testBad} agree {!agreeBad}")
    if let .val (.sealed tt) := a then
      let sT := (runT' (sealedTypeQ 1000 tt) st).map (·.1)
      tab := noteC tab "HO02 (report) a sealed program handed no hint where the reference hands H: its own type (sealedType?) is not H"
        (sT != some (some H)) s!"{role} | type returned {T?.isSome} | own type {match sT with | some (some _) => "some" | some none => "none" | none => "fails"}" w
        (ex ++ s!" | H {clip H.pp 60} | own {sT.map (·.map (clip ·.pp 60))}")
  tab

/-! ### lead106: the block's call (rows BK00 to BK03; `Steps/MasterBlock.lean`, `BLOCK-HANDOFF.md`'s "lead105: the
three facts' checker halves as sweep tests")

At a recorded match whose block is closed off, the block's call is seen through its sub-runs: `evalCall`'s head (the
closure `closeBlock` builds, `.val (.clo [] (.fix ⟨"_"⟩ hs ds cod none body) rd)`, at the match's depth and privacy),
then its arguments (as many as the domains `ds`), then the block's body one call below. The call point is replayed as
`CH01` replays it (the last argument pushed, at its returned type or else the block's domain, `given`). -/

/-- `Meaning.blockSplitOf` (`Run.lean`, not imported here), copied: the split a block's captures determine (every strict
prefix of a capture, split by its declaration's only constructor, `some 0`). -/
def blockSplitOfE (caps : List (Place × Nat)) : List (Place × Option Nat) :=
  caps.flatMap fun qk =>
    let (r, ss) := qk.1.steps
    (List.range ss.length).map fun k => ((ss.take k).foldl (fun acc st => match st with
      | .deref => .deref acc | .proj i => .proj i acc | .field g => .field g acc) (Place.var r), some 0)

/-- lead106: `closeBlock`'s captures re-run at a match's core entry after the scrutinee's access (`accessPath`,
`accessNeutralHead`: in a run that is not type-checking, the state `closeBlock` starts from): the state after the access
and `blockCaptures`' result (from `staticJoin`'s moved places, as `closeBlock` runs it). -/
def blockCapsReplayE (stC : MState) (q : Place) (mt : Term) :
    Option (MState × Array (Place × Nat) × List (Place × Option Nat)) :=
  match runT' (do accessPath 1000 q; accessNeutralHead 1000 q) stC with
  | none => none
  | some (_, stS) => match runT' (do let (_, mv) ← staticJoin 1000 mt; blockCaptures 1000 mt mv) stS with
    | some ((caps, spl, _), _) => some (stS, caps, spl)
    | none => none

/-- lead106: the class at a recorded run `p` (`blockClassAt`). -/
def blockClassE (p : OpenE) : Bool := blockClassAt p.st p.t p.own

/-- lead106: BK01 (`BlockCallPtG`'s checker half) at the call point `stc` of a block match `p` of the class (core entry
`stC`, the state after the access `stS`, the head's run `h` holding `anon` = `.clo [] (.fix _ _ ds _ _ body) rd`, the
ordered captures `capsL` and the split `spl` from the re-run, the body's run `bo`): (a) as `CH01`; (b) the top frame's
temporaries end with `anon` then the `n` arguments: a borrow at a capture by `&`, none in place, at a
capture by move only where the place held one (restated, lead106); (c) `anon`'s body is
`blockBody spl capsL mt`; (d) its readings are each ordered capture's declared reading (`placeDecl` at the head's entry),
under `.ref` for mode `1`; (e) the ordered captures are the table's `blockCaps` at the state after the access (its
readings and entry set); (f) `Kept` and the goal from the core entry to `stc`; (g) the call's flags as the body's run
shows them: unchecked, handed the hint the match was handed. -/
def blockPtViols (inv : Bool) (p : OpenE) (stC stS stc : MState) (anon : Value) (body : Term)
    (rd : List (DeclInfo × Value)) (capsL : List (Place × Nat)) (spl : List (Place × Option Nat)) (n : Nat)
    (h bo : OpenE) : List String := Id.run do
  let mut out : List String := []
  -- (a)
  if stc.tailNext then out := out ++ ["(a) tailNext"]
  out := out ++ (stCleanViols stc).map ("(a) clean: " ++ ·) ++ (if inv then (invViolsE stc).map ("(a) Inv: " ++ ·) else [])
  -- (b)
  let temps := (stc.env.back?.map (·.temps)).getD #[]
  let sz := temps.size
  if capsL.length != n then out := out ++ [s!"(b) captures {capsL.length} ≠ domains {n}"]
  if sz < n + 1 then out := out ++ [s!"(b) {sz} temporaries < {n + 1}"]
  else
    if temps[sz - n - 1]! != anon then out := out ++ ["(b) the closure is not below the arguments"]
    -- lead106 (the whole sweep's 9 gated hits, RESTATED): an argument is NOT a borrow exactly at a capture by `&`: a
    -- capture by move (mode 2) of a place holding a borrow (a borrow variable moved in whole, K1(b)) hands the block that
    -- borrow, and `BlockCallPt` (`label`, `mean`) asks nothing of the kind. Tested: mode 1 gives a borrow; mode 0 none;
    -- mode 2 a borrow only if the place held one at the head's entry (`content`). The converse at mode 2 is not tested.
    for ((q, m), i) in capsL.zipIdx do
      let isB := (temps[sz - n + i]?).any (· matches .borrow ..)
      if m == 1 && !isB then out := out ++ [s!"(b) argument {i}: a capture by `&` gives no borrow"]
      else if m == 0 && isB then out := out ++ [s!"(b) argument {i}: a capture in place gives a borrow"]
      else if m == 2 && isB && !((runT' (content q) h.st).any (·.1 matches .borrow ..)) then
        out := out ++ [s!"(b) argument {i}: a capture by move gives a borrow, the place held none at the head's entry"]
  -- (c)
  if body != Ochr.blockBody spl capsL p.t then out := out ++ ["(c) the closure's body is not blockBody"]
  -- (d)
  match runT' (capsL.mapM fun (q, m) => do
      let d ← withLive true (placeDecl 1000 [] q)
      pure (if m == 1 then DeclInfo.ref d else d)) h.st with
  | some (dd, _) => if rd.map (·.1) != dd then out := out ++ ["(d) the readings are not the captures' declared readings"]
  | none => out := out ++ ["(d) placeDecl fails on re-run"]
  -- (e)
  let tbl := ((Ochr.Meaning.checkerDecisions stS 1000).blockCaps (Ochr.Meaning.DecideScope.topReadings stS)
    (entryOfS stS) p.t).2
  if capsL != tbl then out := out ++ [s!"(e) the table's blockCaps ({tbl.length}) ≠ the ordered captures ({capsL.length})"]
  -- (f)
  out := out ++ (keptE stC stc).map ("(f) Kept: " ++ ·)
  if stC.goal != stc.goal then out := out ++ ["(f) the goal"]
  -- (g)
  if bo.own != some false then out := out ++ [s!"(g) the body's run is {ownStr bo.own}"]
  if bo.hg.1 != p.hg.1 then out := out ++ ["(g) the body's hint is not the match's"]
  return out

/-- lead106: the rows of the block's call at one recorded match `p` (its sub-runs `kids`, in order; `cls` its class,
`exs` its example). BK03 at every match whose block is closed off; BK00 (report), BK01, BK02 at the class. -/
def blockRows (tab0 : Std.HashMap String CStat) (inv : Bool) (w : String) (p : OpenE)
    (pex? : Option (Option (Value × Option Value) × MState))
    (kids : Array (OpenE × Option (Option (Value × Option Value) × MState)))
    (cls : String) (exs : String → String) : Std.HashMap String CStat := Id.run do
  let mut tab := tab0
  let some mq := (match p.t with | .matchInd q _ _ => some q | .matchNat q _ _ => some q | _ => none) | return tab
  if !placeDirectE mq then return tab
  let same (c : OpenE) : Bool := c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth
  -- the block's head: `closeBlock`'s closure, evaluated by `evalCall` at the match's depth and privacy
  let some hi := kids.findIdx? (fun (c, _) => same c && (c.t matches .val (.clo [] (.fix ⟨"_"⟩ _ _ _ none _) _)))
    | return tab
  let (h, _) := kids[hi]!
  let .val anon := h.t | return tab
  let .clo [] (.fix _ _ ds _ _ body) rd := anon | return tab
  let stC := coreEntryE p.st (p.own == some true) p.t
  let rep := blockCapsReplayE stC mq p.t
  -- BK03 (`BlockSplitSelectsG`, CHECKER only): a universal fact about `blockCaptures`' runs, tested at the re-run of
  -- every closed-off block's captures (every mode; in a typed run the re-run's state is not `closeBlock`'s, still a run)
  match rep with
  | some (_, caps, spl) =>
    let a := Ochr.blockSel spl p.t
    let b := Ochr.blockSel (blockSplitOfE (Ochr.blockCapOrder caps).toList) p.t
    tab := noteC tab "BK03 BlockSplitSelectsG (checker only): blockSel at blockCaptures' split = blockSel at blockSplitOf of its ordered captures (every closed-off block's captures, re-run after the access)"
      (a != b) cls w (exs s!"split {spl.length}, captures {caps.size}")
  | none =>
    tab := noteC tab "BK03r (report) a closed-off block whose captures do not re-run (the access or blockCaptures fails)"
      true cls w (exs "")
  if !blockClassE p then return tab
  -- the class: the call's arguments (the sub-runs between the head and the body one call below), the body
  let bi := ((kids.toList.drop (hi + 1)).findIdx? fun (c, _) =>
    c.st.depth == p.st.depth + 1 && c.st.privateDepth == p.st.privateDepth).map (· + hi + 1)
  let argRuns := ((kids.toList.take (bi.getD kids.size)).drop (hi + 1)).filter fun (c, _) => same c
  let reason : String :=
    if ds.isEmpty then "no captures (outside the class)"
    else if rep.isNone then "the captures do not re-run"
    else if argRuns.length != ds.length then s!"arguments found {argRuns.length} ≠ domains {ds.length}"
    else if bi.isNone then "no body run one call below"
    else "found"
  tab := noteC tab "BK00 (report) the class of stepBlockMatchInd/Nat (BlockClass, unchecked): selected runs, by whether the block's call is found"
    true s!"{cls} | {reason}" w (exs reason)
  if reason != "found" then return tab
  let some (stS, caps, spl) := rep | return tab
  let capsL := (Ochr.blockCapOrder caps).toList
  let n := ds.length
  -- the call point (`CH01`'s replay): the last argument pushed, at its returned type or else the block's domain
  let some (_, some (some (vA, TA), bA)) := argRuns.getLast? | return tab
  let domT : Option Value := match ds.getLast? with
    | some (.val T) | some (.ascribe (.val T) _) => some T | _ => none
  let some (bo, bex?) := bi.bind (kids[·]?) | return tab
  match runT' (pushTemp vA (TA <|> domT) "evalCall") bA with
  | none =>
    tab := noteC tab "BK01 BlockCallPtG (checker half): at the block's call point (a)-(g) (tail flag, clean, Inv; anon then the arguments, a borrow at `&`, none in place, by move only where the place held one; body blockBody; readings; the table's captures; Kept and goal; the body unchecked at the match's hint)"
      true cls w (exs "the call point's push fails on re-run")
  | some (_, stc) =>
    let vs := blockPtViols inv p stC stS stc anon body rd capsL spl n h bo
    tab := noteC tab "BK01 BlockCallPtG (checker half): at the block's call point (a)-(g) (tail flag, clean, Inv; anon then the arguments, a borrow at `&`, none in place, by move only where the place held one; body blockBody; readings; the table's captures; Kept and goal; the body unchecked at the match's hint)"
      (!vs.isEmpty) cls w (exs s!"{vs.take 3}")
    -- BK01m (report): the call points where a capture by move hands the block a borrow (the case BK01's (b) was restated
    -- for: as first written, "a borrow exactly at `&`", it was violated there, 9 gated runs of the whole suite)
    let tmpc := (stc.env.back?.map (·.temps.toList)).getD []
    let argVs := tmpc.drop (tmpc.length - n)
    let movedB := (capsL.zip argVs).filter fun ((_, m), v) => m == 2 && (v matches .borrow ..)
    tab := noteC tab "BK01m (report) a block's call point where a capture by move hands the block a borrow"
      (!movedB.isEmpty) cls w (exs s!"{movedB.length} such arguments")
    -- BK02 (`BlockCallFnG`'s checker half) over the block's call, from `stc` to the match's exit `st₁` (the call's
    -- exit seen after `closeBlock`, `evalMatch*` and `evalAt`'s return), reading the body's exit (the state at `popBody`)
    let isRef := stC.curDecl matches some (.ref _)
    match bex?, pex? with
    | some (_, bB), some (some (v₁, T₁), st₁) =>
      let mut vs : List String := []
      -- (a) the block frame's temporaries empty at `popBody`
      if topTempsN bB != 0 then vs := vs ++ [s!"(a) the block frame holds {topTempsN bB} temporaries at popBody"]
      -- (b) `Kept stc st₁`
      vs := vs ++ (keptE stc st₁).map ("(b) Kept: " ++ ·)
      -- (c, its cheap part) the result is a borrow exactly when the match's declared reading is
      if (v₁ matches .borrow ..) != isRef then vs := vs ++ [s!"(c') the result is a borrow {v₁ matches .borrow ..}, declared a borrow {isRef}"]
      -- (e) the waiting temporaries below the exit's profile kept or ended (`korScan`, as KO14 for the call's front)
      let P := profS stc
      let (kb, _, _) := korScan (P.modify (P.length - 1) (· - (n + 1))) stc st₁
      vs := vs ++ (kb.take 2).map ("(e) " ++ ·)
      -- (f) `st₁` clean, `Inv`, with the result in flight (as Y05 reads an exit: `withFlight`)
      let stF := withFlight st₁ (some (v₁, T₁))
      vs := vs ++ (stCleanViols stF).map ("(f) clean: " ++ ·) ++ (if inv then (invViolsE stF).map ("(f) Inv: " ++ ·) else [])
      tab := noteC tab "BK02 BlockCallFnG (checker half): over the block's call (a) no temporary in the block frame at popBody, (b) Kept, (c') the result a borrow exactly when declared one, (e) waiting temporaries kept or ended, (f) the exit clean and Inv with the result in flight"
        (!vs.isEmpty) cls w (exs s!"{vs.take 3}")
      -- (c) THE POP, on the checker's own loans: the labels live at the exit (the result in flight) are those live at
      -- `popBody` (the body's result pushed on the frame below, the block frame dropped: so without the borrows the
      -- block frame holds) below the frame's start (the body's entry's `nextLoan`, after `pushSelf`/`pushBind`) other
      -- than the body's result's own label, plus the result's label exactly when the declared reading is a borrow
      -- (`callFn` renames the body's borrow into the label `g` it reserved at the call point, D99)
      if let some (some (vB, TB), _) := bex? then
        let start := bo.st.nextLoan
        let k : Option Nat := match vB with | .borrow l _ => some l | _ => none
        let eP := bB.env.pop
        let envP := eP.modify (eP.size - 1) fun fr => { fr with temps := fr.temps.push vB, tempTys := fr.tempTys.push TB }
        let resL : List Nat := match v₁ with | .borrow l _ => [l] | _ => []
        let srt (xs : List Nat) : List Nat := (xs.eraseDups.toArray.qsort (· < ·)).toList
        let E := srt (((liveLabels envP).filter fun l => l < start && some l != k) ++ (if isRef then resL else []))
        let A := srt (liveLabels (withFlight st₁ (some (v₁, T₁))).env)
        tab := noteC tab "BK02c BlockCallFnG (c) (checker half): the pop's loans: live at the exit = live at popBody outside the block frame, below the frame's start, but the body's result's, plus the result's label exactly when declared a borrow"
          (A != E) cls w (exs s!"exit {A}, expected {E}; start {start}, body's result {k}, declared a borrow {isRef}")
      -- (d) [LEND], its inclusion: at a match declared a borrow, every site of every borrow argument's label at the call
      -- point (before the frame) is a site of the result's label at the exit (by position and path)
      if isRef then
        let tmp := (stc.env.back?.map (·.temps.toList)).getD []
        let argLs := (tmp.drop (tmp.length - n)).filterMap fun | .borrow l _ => some l | _ => none
        let stF := withFlight st₁ (some (v₁, T₁))
        let gS := match v₁ with | .borrow g _ => envSitesOf stF.env g | _ => []
        let miss := argLs.flatMap fun l => (envSitesOf stc.env l).filter fun s =>
          !gS.any fun s' => s'.pos == s.pos && pathKey s'.path == pathKey s.path
        tab := noteC tab "BK02d BlockCallFnG (d) [LEND] (checker half), its inclusion: at a match declared a borrow, every site of every borrow argument's label at the call point is a site of the result's label at the exit (position and path)"
          (!miss.isEmpty) cls w (exs s!"borrow arguments {argLs}, {miss.length} sites missing, the result's sites {gS.length}")
      -- (d)'s rest: not tested; the runs where it would be, by the declared reading
      tab := noteC tab "BK02r (report) BlockCallFnG (d) [LEND]: the fill flag and 'nothing else new' NOT TESTED; the class's runs whose call is found, by declared reading"
        true s!"{cls} | declared a borrow {isRef}" w (exs "")
    | _, _ =>
      tab := noteC tab "BK02 BlockCallFnG (checker half): over the block's call (a) no temporary in the block frame at popBody, (b) Kept, (c') the result a borrow exactly when declared one, (e) waiting temporaries kept or ended, (f) the exit clean and Inv with the result in flight"
        true cls w (exs "the body or the match has no successful exit")
  return tab

/-- lead162 (CH02): every value the state holds (each binding's and each temporary's), with where it is. -/
def heldValues (st : MState) : List (String × Bool × Value) := Id.run do
  let mut acc : List (String × Bool × Value) := []
  for fi in [0:st.env.size] do
    let fr := st.env[fi]!
    for bi in [0:fr.binds.size] do
      let bd := fr.binds[bi]!
      acc := (s!"binding {bd.hint.name} (frame {fi}, slot {bi})", true, bd.val) :: acc
    for ti in [0:fr.temps.size] do
      acc := (s!"temporary {ti} (frame {fi})", false, fr.temps[ti]!) :: acc
  return acc.reverse

/-- lead165 (PS01): every function-type value inside a value: itself, its parts, and the values in its code, at any depth. -/
partial def piValsDeep (v : Value) : List Value :=
  let here : List Value := match v with | .tPi .. => [v] | _ => []
  let kids : List Value := match v with
    | .succ w | .tRef w | .borrow _ w | .gloan _ w => [w]
    | .tEq A a b => [A, a, b]
    | .ind _ _ _ ps fs => ps ++ fs
    | .tInd _ fs => fs
    | .clo cs _ rd | .tPi cs _ rd => cs ++ rd.map (·.2)
    | _ => []
  here ++ (kids ++ codeVals v).flatMap piValsDeep

/-- lead168: a type value's form, for the rows' classes. -/
def tyFormS : Value → String
  | .tNat => "Nat" | .tUnit => "Unit" | .tRef _ => "&A" | .tEq .. => "Eq" | .tInd n _ => s!"data {n}"
  | .tPi .. => "Π" | .sort l => s!"sort {l}" | .abs _ => "an unknown" | .sealed _ => "a sealed program"
  | .proof => "⋆" | .bot => "⊥" | _ => "another value"

def isTyFormS : Value → Bool
  | .tNat | .tUnit | .tRef _ | .tEq .. | .tInd .. | .tPi .. | .sort _ => true
  | _ => false

/-- lead168: the private copy a formation test runs on (`tyOkS`). -/
def shadowSt (st0 : MState) : MState :=
  { st0 with
      curDecl := none
      tailDecl := none
      headEval := false
      inPlace := false
      tailNext := false
      curTail := false
      wantTy := false
      wantHere := false
      deferCallTy := false
      deferHere := false
      liveScope := false
      copying := false
      erasedDepth := 0
      obsFrame := none
      lastErased := false
      lastProof := false }

/-- lead170 (the orchestrator's ruling (4); lead168's finding 2): `Machine.checkParams` as TS01's shadow runs it, with
the borrow test at each parameter's ROOT only (the parameter is not itself a borrow type `&A`, as D177's root test),
not `noBorrowParam`'s walk (`Value.typeHasRef`), which enters a sealed side's code (ClosingOff.IdInBlock's goal: a
block's binder type `&Nat` inside a sealed side of an `Eq`, 110 stored types). A parameter that is a type is re-run by
the shadow's own recursion (`tyOkS`), so `List(List(&Nat))` still fails, at the inner root. Everything else is
`checkParams`'s text. -/
def checkParamsRootS (fuel : Nat) (d : IndDecl) (n : String) (vs : Array Value) (tys : Array (Option Value)) :
    M Unit := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  privately do
    pushFrame
    for (((h, PT), v), T) in (d.params.zip vs.toList).zip tys.toList do
      let A ← evalType fuel' PT
      expectTy fuel' s!"the parameter {h.name} of {n}" T A
      if v matches .tRef _ then err s!"{n} at {v}: a parameter is a borrow type (the root test)"
      let pd' ← withLive true (typeDecl fuel' false [] [] PT)
      pushBind h (some A) v pd'.isProof pd'

/-- lead168 (TS01, lead167's S-0): the computable SHADOW of `Strict.TyOk` (Strict/VOkDef.lean): the checker's own
formation tests re-run on the stored type value, each on a private copy of the state (`runT'`): `.sort l` with `l ≤ 3`
(`.sort 3` is (E1), counted apart by the row); an unknown or a sealed program whose sort the checker reads (`sortOf?`);
`&A`: `A` borrow-free and `isBorrowable` (`sortOf? A = some 1`), as `.ref`'s formation; `Eq(A, a, b)`: `A` a type and each
side's type (`valType?`) converting to `A` (`expectTy`; a side with no readable type is not tested, as `expectTy` with
`none`); `D(ps)`: `checkParams` (each parameter against its declared type, with the earlier ones bound; no borrow
parameter, since lead170 tested at the parameter's root: `checkParamsRootS`) at the parameters' `valType?`; a Π-type: its sort read (`sortOf?`). Recursing into a carrier, a borrowed type,
and a parameter that is a type. The failures' reasons (empty: passes). -/
partial def tyOkS (st0 : MState) (T : Value) : List String :=
  -- the private copy: the run's one-shot flags and modes off (a formation test runs as at a fresh `eval`'s start;
  -- left on, a `curDecl` handed to the next `eval` fires the pre-pass's INTERNAL check on the test's own terms)
  let st : MState := shadowSt st0
  let run {α : Type} (x : M α) : Option α := (runT' x st).map (·.1)
  let sorted (x : Value) : Bool := ((run (sortOf? 1000 x)).join).isSome
  match T with
  | .tNat | .tUnit => []
  | .sort l => if l ≤ 3 then [] else [s!"a sort above Type₂ (sort {l})"]
  | .abs σ => if sorted T then [] else [s!"the unknown σ{σ} is not read as a type (sortOf? none)"]
  | .sealed _ => if sorted T then [] else ["a sealed program not read as a type (sortOf? none)"]
  | .tPi .. => if sorted T then [] else ["a Π-type whose sort the checker does not read (sortOf? none)"]
  | .tRef A =>
    (if A.typeHasRef then ["&A: A holds a borrow type"] else []) ++
    (if run (isBorrowable 1000 A) == some true then []
     else [s!"&A: A not in Type₀ (sortOf? {(run (sortOf? 1000 A)).join})"]) ++
    (tyOkS st A).map ("inside &A: " ++ ·)
  | .tEq A a b =>
    let side (nm : String) (x : Value) : List String := match runMachine (valType? 1000 x) st 200000 with
      | (.fail (.error e _), _, _) => [s!"Eq: the type of the {nm} side fails: {clip e 300}"]
      | (.fail (.stuck _), _, _) | (.exhausted _, _, _) => [s!"Eq: the type of the {nm} side does not finish"]
      | (.ok none _, _, _) => []
      | (.ok (some Tx) _, _, _) => if run (conv 1000 Tx A) == some true then []
          else [s!"Eq: the {nm} side's type {clip Tx.pp 60} is not {clip A.pp 60}"]
    (if sorted A then [] else ["Eq: the carrier is not a type"]) ++ (tyOkS st A).map ("Eq's carrier: " ++ ·) ++
      side "left" a ++ side "right" b
  | .tInd n ps =>
    let chk : M Unit := do
      let d ← lookupInd n
      if d.params.length != ps.length then err s!"{ps.length} parameters, {d.params.length} declared"
      -- lead170 (ruling (4), lead168's finding 2): the borrow test at the parameter's root only
      checkParamsRootS 1000 d n ps.toArray (← ps.mapM (valType? 1000)).toArray
    (match runMachine chk st 200000 with
     | (.ok _ _, _, _) => []
     | (.fail (.error e _), _, _) => [s!"data {n}: checkParams fails: {clip e 400}"]
     | (.fail (.stuck _), _, _) => [s!"data {n}: checkParams is stuck"]
     | (.exhausted _, _, _) => [s!"data {n}: checkParams does not finish"]) ++
    (ps.filter isTyFormS).flatMap fun p => (tyOkS st p).map (s!"data {n}'s parameter: " ++ ·)
  | v => [s!"not a type value ({tyFormS v}: {clip v.pp 60})"]

/-- lead168: the shadow of `K.uc` (the unchecked suffix's first frame) at a recorded run: `none` at a checked run (and a
tail run under one); at an unchecked run, the top frame at the entry of the outermost unchecked run around it, walking up
through unchecked and tail runs to the first checked one, capped by the run's own top frame (a fresh environment: a
sealed re-run, a comparison, a stuck scrutinee at frame 0). `UcEntry` asks `k < st.env.size`. -/
def ucShadow (p : OpenE) (ancs : List OpenE) : Option Nat := Id.run do
  if p.own == some true then return none
  let mut k : Option Nat := none
  for q in p :: ancs do
    if q.own == some true then break
    if q.own == some false then
      k := some (min (k.getD (q.st.env.size - 1)) (q.st.env.size - 1))
  return k.map (min (p.st.env.size - 1))

/-- The seams of every run of one verdict's trace, and the named facts tested at them (lead79). -/
def seamPass (tab0 : Std.HashMap String CStat) (priv inv : Bool) (gamma : List String) (w : String)
    (closed : Array (OpenE × Option (Option (Value × Option Value) × MState)))
    (bads : Std.HashMap Nat (Bool × Bool)) : Std.HashMap String CStat := Id.run do
  let mut tab := tab0
  let mut byId : Std.HashMap Nat (OpenE × Option (Option (Value × Option Value) × MState)) := {}
  let mut kids : Std.HashMap Nat (Array Nat) := {}
  let mut ftSeen : Std.HashSet String := {}     -- lead159: FT01/FT02 count each fill text once per run
  let mut tyCache : Std.HashMap String (List String) := {}  -- lead168: TS01's shadow, by closed type
  for (o, ex?) in closed do
    byId := byId.insert o.id (o, ex?)
    if let some q := o.par then kids := kids.insert q ((kids.getD q #[]).push o.id)
  for (p, pex?) in closed do
    if !priv && p.st.privateDepth > 0 then continue
    let pg := gateOf p pex?
    let ks := (kids.getD p.id #[]).qsort (· < ·)
    let (pEB, pXB) := bads.getD p.id (false, false)
    let pvS := if p.st.privateDepth > 0 then "private" else "public"
    let clsOf (g : Bool) (r : String) := s!"{former p.t} | {ownStr p.own} | {r} | {pvS}{if g then " | GATED" else ""}"
    let exs (d : String) := s!"{w}: {former p.t} [{ownStr p.own}, {pvS}, depth {p.st.depth}] called from {p.caller}: {clip d 300}; term {clip (p.t.pp []) 160}"
    -- lead165 (the orchestrator's ruling (L), 23 December): LS01, the reading mode at every recorded evaluation's entry
    -- (`ModeR.liveScope`: the checker's procedure reads beyond a scope from the top frame only with the flag set)
    tab := noteC tab "LS01 (gat·ing) the reading mode is off at an evaluation's entry (liveScope = false, ModeR.liveScope)"
      p.st.liveScope (clsOf pg "own") w (exs "liveScope set at the entry")
    -- lead165: PS01, `PiSortTableG` (row 302): at every function-type value the term embeds or the entry state holds, the
    -- decision table's `piSort` (as `DecTab` ties it: `checkerDecisions₀`'s field, the procedure on the uncaptured term at
    -- `scopeState st sc`, `sc` the captures' recorded readings) against the checker's `sortOf` of the captured value
    let pis : List Value := ((termCodeVals p.t) ++ (heldValues p.st).map (·.2.2)).flatMap piValsDeep |>.eraseDups
    for pv in pis do
      if let .tPi cs t rd := pv then
        let sc := ((rd.take cs.length).map (·.1)).reverse
        match (runT' (sortOf 1000 pv) p.st).map (·.1) with
        | some l =>
          let lt := (Ochr.Meaning.checkerDecisions₀ p.st 1000).piSort sc t
          tab := noteC tab "PS01 (gat·ing) the table's piSort of a function-type value is the checker's sortOf (PiSortTableG)"
            (lt != l) (clsOf pg "own") w (exs s!"checker {l}, table {lt}: {clip pv.pp 160}")
        | none =>
          tab := noteC tab "PS01n (report) a function-type value whose sort the checker does not compute at the entry"
            true (clsOf pg "own") w (exs s!"{clip pv.pp 160}")
    -- lead162 (CH01, CH02; lead158 §4): the function under check (a frame on the [Rec] stack) as a call's head only.
    -- CH01: the term under evaluation satisfies `Term.headOnlyN` for it (the entry condition `Term.CurHeadOnly`).
    -- CH02: at a run that is not type-checking, no binding and no temporary holds it (the state clause replacing
    -- `UcCurHeadG`); CH02t (report): at a type-checking run, which do (the design: only the self slot).
    let curNs : List String := (p.st.recStack.filterMap fun ctx => match ctx.fn with
      | .gfn g => some g | _ => none).eraseDups
    -- the run that reads a call's global head (`.val (.gfn _)`, `.const _`): the design's call step reads it without
    -- the induction hypothesis (two inversions of `eval`), so it is not a run the entry condition is owed at; it is
    -- recognised as the parent's head where the parent is a call of that head satisfying the predicate (so no
    -- argument is the same term)
    let parT? : Option Term := p.par >>= fun q => (byId.get? q).map (·.1.t)
    -- the runs around this one, nearest first
    let ancs : List OpenE := Id.run do
      let mut acc : Array OpenE := #[]
      let mut cur := p.par
      for _ in [0:200] do
        match cur >>= byId.get? with
        | some (q, _) => acc := acc.push q; cur := q.par
        | none => break
      return acc.toList
    let ancTs : List Term := ancs.map (·.t)
    -- CH04: the untyped run's origin: the outermost untyped run around it (nearest-first walk) and the run that started it
    let (uT, uPar) : Term × String := Id.run do
      let mut u := p.t
      let mut parS := "the top"
      for q in ancs do
        if q.own == some false then u := q.t
        else
          parS := s!"{former q.t} ({ownStr q.own})"
          break
      return (u, parS)
    for g in curNs do
      -- CH03 (report, lead162): the narrowed state clause, at EVERY run kind: no binding other than the self slot holds
      -- the function under check (anywhere inside), and a temporary holds it only under a pending call (an enclosing
      -- run is a call: of a global head naming it, or of a place head)
      for (d, b, v) in (heldValues p.st).filter fun (_, _, v) => !v.headOnlyN g do
        let selfSlot := b && d.startsWith s!"binding {g} "
        let under : String :=
          if ancTs.any fun t => match t with | .call h _ _ => h == .val (.gfn g) || h == .const g | _ => false then "under a call of a global head naming it"
          else if ancTs.any fun t => t matches .call (.place _) _ _ then "under a call of a place head"
          else "under no call"
        let bad := !selfSlot && (b || under == "under no call")
        tab := noteC tab "CH03 (report) narrowed state clause: only the self slot, and a pending call's head temporary, hold the function under check"
          bad s!"{former p.t} | {ownStr p.own} | {if selfSlot then "the self slot" else if b then "another binding" else s!"a temporary {under}"} | {if v == .gfn g then "at the root" else "inside"} | {pvS}{if pg then " | GATED" else ""}"
          w (exs s!"under check {g}; {d} = {clip v.pp 80}")
      -- CH04 (report, lead162, the orchestrator's ruling on CH02): at an evaluation that is not type-checking whose top
      -- frame (the frame its places read) holds the function's self slot (the binding named as the function), does the
      -- term mention the self place (its root, `.var` index `size - 1 - slot`, shifted under the term's binders)?
      if p.own == some false then
        if let some top := p.st.env.back? then
          if let some s := top.binds.toList.findIdx? (·.hint.name == g) then
            let r := top.binds.size - 1 - s
            let occs := p.t.freeOccs.filter (·.1 == r)
            let mention := if occs.isEmpty then "no mention" else
              if headOnly (fun d q => q.root == d + r) 0 p.t then "only as a call's head" else "elsewhere (not only a call's head)"
            let kindS := s!"started by {former uT} under {uPar}"
            tab := noteC tab "CH04 (report) a run that is not type-checking, the self slot in its top frame: the term mentions the self place"
              (!occs.isEmpty) s!"{kindS} | {mention} | typing flag {p.st.typing} | {w} | {pvS}{if pg then " | GATED" else ""}" w
              (exs s!"under check {g}, self place #{r}; mentions {occs.length}: {occs.take 2 |>.map fun (_, q, _) => q.pp []}; top frame {top.binds.toList.map (·.hint.name)}; around it {ancTs.take 3 |>.map fun t => clip (t.pp []) 200}")
            tab := noteC tab "CH04k (report) CH04's tested runs by the construct that started the untyped run" true
              s!"{kindS} | {mention} | typing flag {p.st.typing}{if pg then " | GATED" else ""}" w (exs s!"under check {g}")
      let ok := p.t.headOnlyN g
      let headRead : Bool := match parT? with
        | some (.call f _ _) => f.isGlobalHead && f == p.t && (parT?.map (·.headOnlyN g)) == some true
        | _ => false
      if headRead then
        tab := noteC tab "CH01h (report) a call's global head, read by the call step (not owed the entry condition)"
          (!ok) (clsOf pg "own") w (exs s!"under check {g}")
      else
        tab := noteC tab "CH01 (gat·ing) the term under evaluation names the function under check only as a call's head (Term.headOnlyN)"
          (!ok) (if ok then clsOf pg "own" else s!"{clsOf false "own"} | {w} | under check {g}{if pg then " | GATED" else ""}") w (exs s!"under check {g}")
      let held := (heldValues p.st).filter fun (_, _, v) => !v.headOnlyN g
      let rootS (v : Value) : String := if v == .gfn g then "at the root" else "inside"
      if p.own == some false then
        let whoS (d : String) (b : Bool) : String :=
          if !b then "a temporary" else if d.startsWith s!"binding {g} " then "the self slot (named as the function)" else "another binding"
        let cls := match held.head? with
          | some (d, b, v) => s!"{clsOf false "own"} | {whoS d b} {rootS v} | typing flag {p.st.typing} | {w} | under check {g}{if pg then " | GATED" else ""}"
          | none => clsOf pg "own"
        tab := noteC tab "CH02 (report) (was gat·ing: FALSE AS STATED, OPEN.md row 304) at a run that is not type-checking no binding and no temporary holds the function under check"
          (!held.isEmpty) cls w (exs s!"under check {g}; {held.take 2 |>.map fun (d, _, v) => s!"{d} = {clip v.pp 80}"}")
        let k := p.st.env.size - 1
        let heldTop := held.filter fun (d, _, _) => (d.splitOn s!"(frame {k}, ").length > 1 || d.endsWith s!"(frame {k})"
        tab := noteC tab "CH02n (report) CH02 narrowed to the TOP frame (the bindings and temporaries the run's places read)"
          (!heldTop.isEmpty) (match heldTop.head? with
            | some (d, b, v) => s!"{former p.t} | {whoS d b} {rootS v} | typing flag {p.st.typing} | {pvS} | {w} | under check {g}{if pg then " | GATED" else ""}"
            | none => clsOf pg "own") w (exs s!"under check {g}; {heldTop.take 2 |>.map fun (d, _, v) => s!"{d} = {clip v.pp 80}"}")
        for (d, b, v) in held do
          tab := noteC tab "CH02k (report) CH02's holders by kind (every holder at every violating run)" true
            s!"{former p.t} | {ownStr p.own} | {whoS d b} {rootS v} | typing flag {p.st.typing} | {pvS}{if pg then " | GATED" else ""}" w
            (exs s!"under check {g}; {d} = {clip v.pp 80}")
      else
        for (d, b, v) in held do
          let who := if !b then "a temporary" else if d.startsWith s!"binding {g} " then "the self slot (named as the function)" else "another binding"
          tab := noteC tab "CH02t (report) at a type-checking run, the holders of the function under check" true
            s!"{who} {rootS v} | {pvS}{if pg then " | GATED" else ""}" w (exs s!"under check {g}; {d} = {clip v.pp 80}")
    -- lead168 (lead167's design; the orchestrator's ruling of 23 December: MEASURE FIRST): TS01, TS02 (S-0, S-0b),
    -- SF01, SF02, SF03 (F-0, F-0b, F-0c), over the definitions' mirrors (`Steps.tyHeldList`, Steps/Statements.lean;
    -- `MState.selfSlots`, `Term.selfHeadOnlyRaw`, `MState.wfSelfBad`, Strict/Comb.lean) and `tyOkS`, the shadow of
    -- `Strict.TyOk`. The boundary `K.uc` by `ucShadow`. "entry"/"exit": the run's recorded entry and exit states.
    let gS := if pg then " | GATED" else ""
    let ucS := ucShadow p ancs
    let ucStr := match ucS with | none => "no boundary" | some k => s!"boundary {k}"
    let stsE : List (String × MState) := ("entry", p.st) :: (match pex? with | some (_, b) => [("exit", b)] | none => [])
    let posS : Ochr.Meaning.Steps.TyPos → String
      | .bindTy .. => "a binding's type" | .lazyP .. => "a deferred type" | .tempTy .. => "a temporary's type"
      | .absTy _ => "a referenced unknown's type" | .goal => "the goal" | .later => "a deferred call type"
    let formC (T : Value) : String := match T with | .tInd .. => "data" | _ => tyFormS T
    for (whenS, st) in stsE do
      let refd := refdSet st
      let held := Ochr.Meaning.Steps.tyHeldList ucS st (fun σ => refd[σ]?.getD false)
      let mut items : List (String × String × Value) := held.map fun (q, T) => (posS q, s!"{repr q}", T)
      if whenS == "exit" then
        if let some (some (v, some T), _) := pex? then
          if !tokThruS v then items := items ++ [("the returned type (the temporary it becomes)", "returned", T)]
      -- TS01: every stored type passes the shadow; `.sort 3` allowed and counted apart (TS01s)
      for (ps, pd, T) in items do
        let key := s!"{st.inds.length}|{st.globals.length}|{T.pp}"
        let cacheable := !((List.range st.absTy.size).any (T.hasAbs ·))
        -- lead170 (the orchestrator's ruling (4); lead168's finding 1): `TyOk`'s block case, a block's function type
        -- (`Strict.BlockPi`, mirrored by `isBlockPiS`), exempt AT THE STORED TYPE ONLY (not inside a carrier or a
        -- parameter, where the definition does not exempt it); the exempted ones counted by TS01b
        let blockPi := isBlockPiS T
        let rs : List String := if blockPi then [] else match (if cacheable then tyCache.get? key else none) with
          | some r => r
          | none => tyOkS st T
        if cacheable && !blockPi then tyCache := tyCache.insert key rs
        if blockPi then
          let cod : String := match T with
            | .tPi _ (.pi _ _ (.val _)) _ => "codomain an embedded value"
            | .tPi _ (.pi _ _ (.ref _)) _ => "codomain &uncheckedBlockType"
            | _ => "codomain uncheckedBlockType"
          tab := noteC tab "TS01b (report) TyOk's block case: a stored block function type (BlockPi), exempt" true
            s!"{ps} | {cod} | {ownStr p.own} | {pvS}{gS}" w (exs s!"{whenS} state, {ps} ({pd}), {ucStr}: {clip T.pp 200}")
        let rk : String := match rs.head? with | some r => clip (r.splitOn ": ").head! 70 | none => ""
        tab := noteC tab "TS01 (gat·ing) every type the state stores (TyHeldAt's positions, guarded by tokAt/tokThru; and the returned type) passes the checker's formation re-run on it (the shadow of TyOk; .sort 3 allowed, TS01s)"
          (!rs.isEmpty) (if rs.isEmpty then clsOf pg "own" else s!"{ps} | {formC T} | {rk} | {ownStr p.own} | {pvS}{gS}") w
          (exs s!"{rs.take 2} AT {whenS} state, {ps} ({pd}), {ucStr}: {clip T.pp 200}")
        if !rs.isEmpty then
          tab := noteC tab "TS01p (report) TS01's violations by program, position and reason" true
            s!"{w} | {ps} | {rk}{gS}" w (exs s!"{whenS} state, {ps} ({pd}), {ucStr}: {clip T.pp 200}")
        tab := noteC tab "TS01k (report) TS01's tested types by position and run kind" true
          s!"{ps} | {ownStr p.own}" w (exs s!"{pd}: {clip T.pp 80}")
        tab := noteC tab "TS01q (report) TS01's tested types by form" true (formC T) w (exs s!"{ps} ({pd}): {clip T.pp 80}")
        if T matches .sort 3 then
          tab := noteC tab "TS01s (report) the (E1) exception: a stored .sort 3 (Type₂, the model's missing universe)" true
            s!"{ps} | {ownStr p.own} | {whenS} | {pvS}{gS}" w (exs s!"{whenS} state, {ps} ({pd}), {ucStr}")
      -- TS02: bindings holding the token (through wrappers) outside the erased positions, at a stored type that fails
      -- the shadow, is a sort at or above Type₂, or is absent (reference type err)
      for fi in [0:st.env.size] do
        let fr := st.env[fi]!
        for bi in [0:fr.binds.size] do
          let bd := fr.binds[bi]!
          if tokThruS bd.val && !(Ochr.Meaning.Steps.tokAt ucS st.env fi bi) then
            let (bad, cls, why) : Bool × String × String :=
              if bd.recUid.isSome then (false, "the self slot (its type is the context's)", "")
              else match bd.ty, bd.lazyTy with
              | some T, _ =>
                let rs := tyOkS st T
                let hi := match T with | .sort l => decide (3 ≤ l) | _ => false
                let srt := ((runT' (sortOf? 1000 T) st).map (·.1)).join
                if !rs.isEmpty then (true, "a stored type that fails the shadow", s!"{rs.take 1} AT {clip T.pp 80}")
                else if hi then (true, "a stored sort at or above Type₂", clip T.pp 80)
                else (false, s!"a stored type that passes, of sort {srt}", clip T.pp 80)
              | none, some _ => (false, "no stored type, deferred", "")
              | none, none => (true, "no stored type and none deferred (reference type err)", "")
            let wrapS := if bd.val matches .proof then "bare ⋆" else "⋆ through wrappers"
            tab := noteC tab "TS02 (report) a binding holding ⋆ outside the erased positions at a stored type that fails the shadow, is a sort at or above Type₂, or is absent"
              bad s!"{cls} | {wrapS} | {ownStr p.own} | {whenS} | {w}{gS}" w
              (exs s!"binding {bd.hint.name} (frame {fi}, slot {bi}), proof flag {bd.proof}, {whenS} state, {ucStr}: {why}")
            tab := noteC tab "TS02k (report) TS02's tested bindings by class" true
              s!"{cls} | {wrapS} | {ownStr p.own} | {whenS}" w (exs s!"binding {bd.hint.name}: {why}")
      -- SF02: `MState.WFSelf` at every state with a function under check on the [Rec] stack
      if st.recStack.any fun c => c.fn matches .gfn _ then
        let bad := st.wfSelfBad
        tab := noteC tab "SF02 (gat·ing) F2: every unmarked binding's value and stored type name a function under check only at a call's head (MState.WFSelf)"
          (!bad.isEmpty) (match bad.head? with
            | some (n, _, _, b) => s!"{whenS} | {ownStr p.own} | {if b.val.headOnlyN n then "its stored type" else "its value"} | {w}{gS}"
            | none => s!"{whenS} | {ownStr p.own} | {pvS}{gS}") w
          (exs s!"{whenS}: {bad.take 2 |>.map fun (n, f, i, b) => s!"{n}: binding {b.hint.name} (frame {f}, slot {i}) = {clip b.val.pp 80} : {b.ty.map fun (T : Value) => clip T.pp 60}"}")
        tab := noteC tab "SF02k (report) SF02's tested states by run kind and state" true
          s!"{whenS} | {ownStr p.own} | {pvS}" w (exs "")
    if !curNs.isEmpty then
      -- SF01: F1 by the slot's MARK, with the guard; the flags wherever it fails without the guard (SF01f)
      let slots := p.st.selfSlots
      let raw := p.t.selfHeadOnlyRaw p.st
      let guard := p.st.inPlace || p.st.headEval
      let slotS := if slots.isEmpty then "no marked slot in the top frame" else "a marked slot in the top frame"
      tab := noteC tab "SF01 (gat·ing) F1: at the self slot's index (found by its mark) the term reads it only as a call's head, outside in-place reads (Term.SelfHeadOnly)"
        (!raw && !guard) (if raw || guard then clsOf pg "own" else s!"{clsOf false "own"} | {w}{gS}") w
        (exs s!"under check {curNs}, self slots {slots}, inPlace {p.st.inPlace}, headEval {p.st.headEval}")
      tab := noteC tab "SF01k (report) SF01's tested runs by run kind and slot" true s!"{ownStr p.own} | {slotS} | {pvS}{gS}" w
        (exs s!"under check {curNs}")
      if !raw then
        tab := noteC tab "SF01f (report) where F1 fails WITHOUT its guard: the flags inPlace, headEval" true
          s!"{ownStr p.own} | inPlace {p.st.inPlace} | headEval {p.st.headEval} | {former p.t} | typing flag {p.st.typing} | {pvS}{gS}" w
          (exs s!"under check {curNs}, self slots {slots}; around it {ancTs.take 2 |>.map fun t => clip (t.pp []) 160}")
      -- SF03: the returned value is `CurFree`, outside the two flags
      if !guard then
        if let some (some (v, _), _) := pex? then
          let badNs := curNs.filter (!v.headOnlyN ·)
          tab := noteC tab "SF03 (gat·ing) F2': outside in-place reads, the value an evaluation returns names the function under check only at a head (Value.CurFree)"
            (!badNs.isEmpty) (if badNs.isEmpty then clsOf pg "own" else s!"{clsOf false "own"} | {if v matches .gfn _ then "at the root" else "inside"} | {w}{gS}") w
            (exs s!"under check {curNs}: returned {clip v.pp 120}")
          tab := noteC tab "SF03k (report) SF03's tested ends by run kind and value" true
            s!"{ownStr p.own} | {valKind v (some none)} | {pvS}{gS}" w (exs "")
    -- lead153 (RE01, report; rows 295 and 164): the holder of a live borrow at a TYPE-CHECKING run's states, by the kind
    -- the checker's end reads (`endBorrow`: the re-test `repackCheck … "a borrow of it ends"` runs only at a holder whose
    -- root is the borrow and whose STORED type (`tyAt`, the `ty` field) is `&A`): a temporary; a binding with a stored
    -- borrow type (the re-test runs); a binding with no stored type (deferred `lazyTy`, or none) or another, or holding the
    -- borrow below its root (the re-test does not run). RE01: every live borrow at the point's entry and exit (a census,
    -- an end's holder is among them); RE01e: those live at the entry and ended by the exit (once per enclosing point).
    if p.own == some true then
      let holderCls (st : MState) (l : Nat) : String × String :=
        match findBorrow st.env l with
        | none => ("no holder", "")
        | some (.temp _ _) => ("a temporary", "")
        | some (.bind f i) =>
          match st.env[f]? >>= (·.binds[i]?) with
          | none => ("no holder", "")
          | some bd =>
            let atRoot := (valAt st.env (.bind f i)) matches .borrow ..
            let ex := s!"{bd.hint.name} ↦ {clip (valAt st.env (.bind f i)).pp 80}, ty {bd.ty.map (clip ·.pp 60)}, deferred {bd.lazyTy.isSome}"
            if !atRoot then ("a binding holding it below its root (no re-test)", ex)
            else match bd.ty with
              | some (.tRef _) => ("a binding with a stored borrow type (the re-test runs)", ex)
              | some _ => ("a binding with a stored type that is no borrow type (no re-test)", ex)
              | none => (if bd.lazyTy.isSome then "a binding with NO stored type, deferred (no re-test)"
                  else "a binding with NO stored type, none (no re-test)", ex)
      let sts : List MState := p.st :: (match pex? with | some (_, b) => [b] | none => [])
      for st in sts do
        for l in liveLabels st.env do
          let (c, ex) := holderCls st l
          tab := noteC tab s!"RE01 (report) a live borrow's holder at a type-checking run's state | {c}" true
            (clsOf pg "own") w (exs s!"label {l}: {ex}")
      if let some (_, b) := pex? then
        let live := liveLabels b.env
        for l in (liveLabels p.st.env).filter (!live.contains ·) do
          let (c, ex) := holderCls p.st l
          tab := noteC tab s!"RE01e (report) a borrow live at a type-checking point's entry and ended by its exit, its holder | {c}" true
            (clsOf pg "own") w (exs s!"label {l}: {ex}")
    -- lead153 (TY01, report; row 9): an evaluation's exit keeps the entry's `typing` flag (`eval`'s wrapper restores it).
    -- The recorded exit cannot tell: the recorder (`located`) sets the exit's flag to the run's own (`ownTyping`), so the
    -- evaluation is RE-RUN from the recorded entry (deterministic) and the real exit's flag compared
    if let some typed := p.own then
      if let some (_, b) := pex? then
        match runT' (eval 1000 typed p.t p.hg.1 p.hg.2) p.st with
        | some (_, s') =>
          tab := noteC tab s!"TY01 (report) the typing flag at an evaluation's exit (re-run) differs from its entry | {ownStr p.own}"
            (p.st.typing != s'.typing) (clsOf pg "own") w (exs s!"entry {p.st.typing}, exit {s'.typing}, recorded exit {b.typing}")
        | none =>
          tab := noteC tab s!"TY01b (report) the re-run from the recorded entry fails where the recorded run succeeded | {ownStr p.own}"
            true (clsOf pg "own") w (exs "")
    -- lead153 (LZ01, report; row 8): a recorded deferred call type (`callTyLater`, and a binding's `lazyTy` it becomes):
    -- does a recorded argument hold a loan?
    let loanIn (v : Value) : Bool := v.anyAtom fun a => (a matches .loan _) || (a matches .gloan ..)
    for st in p.st :: (match pex? with | some (_, b) => [b] | none => []) do
      if let some (_, ws) := st.callTyLater then
        tab := noteC tab s!"LZ01 (report) a recorded deferred call type (callTyLater) whose arguments hold a loan | {ownStr p.own}"
          (ws.any loanIn) (clsOf pg "own") w (exs s!"args {clip (ws.map (·.pp)).toString 160}")
      for fr in st.env.toList do
        for bd in fr.binds.toList do
          if let some (_, ws, _) := bd.lazyTy then
            tab := noteC tab s!"LZ01b (report) a binding's deferred type (lazyTy) whose recorded arguments hold a loan | {ownStr p.own}"
              (ws.any loanIn) (clsOf pg "own") w (exs s!"{bd.hint.name}: args {clip (ws.map (·.pp)).toString 160}")
    -- lead106: the block's call (BK00 to BK03)
    if (p.t matches .matchInd ..) || (p.t matches .matchNat ..) then
      tab := blockRows tab inv w p pex? (ks.filterMap (byId.get? ·)) (clsOf pg "the block's call") exs
    -- lead108: the class of stepMatchTailSev_val (`tailSevMissAt`), against the exclusion the map credited it by before
    -- (unchecked, unerased, several, a constructor value, not the block class): the runs either selects, by which
    if p.t matches .matchInd .. then
      let miss := tailSevMissAt p.st p.t p.own
      let c0 := mapCls p.st p.t p.own
      let has (s : String) : Bool := (c0.splitOn s).length > 1
      let old := has "unchecked" && has "unerased" && has "several" && has "a constructor value" && !has "block class"
      if miss.isEmpty || old then
        let kind :=
          if miss.isEmpty then (if old then "selected (and by the old exclusion)" else s!"selected, NOT by the old exclusion: {c0}")
          else s!"the old exclusion only, the class fails at: {", ".intercalate miss}"
        tab := noteC tab "TS00 (report) the class of stepMatchTailSev_val (exact, tailSevMissAt) against the old exclusion: selected runs and the exclusion's others, by what distinguishes them"
          true (clsOf pg kind) w (exs kind)
    -- lead108: the class of stepMatchTailNat_val (`tailNatMissAt`) at every unchecked match on a number: selected, the
    -- block class, or neither (with the tail class's failing premises)
    if (p.t matches .matchNat ..) && p.own == some false then
      let miss := tailNatMissAt p.st p.t p.own
      let kind :=
        if miss.isEmpty then "selected" else if blockClassAt p.st p.t p.own then "the block class"
        else s!"neither, the tail class fails at: {", ".intercalate miss}"
      tab := noteC tab "TN00 (report) the class of stepMatchTailNat_val (exact, tailNatMissAt) at every unchecked match on a number: selected, the block class, or neither (by the failing premise)"
        true (clsOf pg kind) w (exs kind)
    -- the map (lead81, task 2): every COVERED (gated) run, by former and the case its step's derivation splits on
    if pg then
      tab := noteC tab "Z00 (report) MAP: covered runs by former and case" true (mapCls p.st p.t p.own p.hg.1) w ""
    -- task 3 (lead81, docs/31 D418): the constructor application's seams, at every covered UNERASED run (the table's
    -- reading at the start no proof): its direct sub-runs in order, by role
    if pg && p.own.isSome && (p.t matches .ctor ..) && (declOfAt p.st p.t).map (·.isProof) != some true then
      if let .ctor cty cc ch pts as := p.t then
        let mut sig : Array String := #[]
        for k in ks do
          let some (c, _) := byId.get? k | continue
          let r := if c.st.privateDepth > p.st.privateDepth then
              (if pts.contains c.t then "P" else s!"priv:{former c.t}")
            else if c.st.depth > p.st.depth then s!"deep:{former c.t}"
            else if as.contains c.t then s!"F{if c.hg.1.isSome then "h" else "-"}{(ownStr c.own).take 1}"
            else s!"other:{former c.t}"
          sig := sig.push r
        let cls := s!"{ownStr p.own} | params {pts.length} | fields {as.length} | hint {p.hg.1.isSome} | {", ".intercalate sig.toList}"
        tab := noteC tab "Q00 (report) ctor (unerased): its sub-runs in order" true cls w (exs "")
        -- Q00b: the declaration's parameters and where the record comes from before the fields (the reference's `rh`):
        -- written, none to know, the hint's, or not before the fields (solved from the fields' types)
        let np := match p.st.inds.find? (·.name == cty) with | some d => d.params.length | none => 0
        let rhS := if !pts.isEmpty then "written" else if np == 0 then "no parameters" else
          match p.hg.1 with
          | some (.tInd m ps) => if m == cty && ps.length == np then "the hint's" else "from the fields"
          | _ => "from the fields"
        tab := noteC tab "Q00b (report) ctor (unerased): the record before the fields" true
          s!"{ownStr p.own} | {rhS} | fields {if as.isEmpty then "none" else "some"}" w (exs "")
        -- the field runs: the direct sub-runs at the ctor's depth and privacy whose term is a field, in order
        let fieldRuns : Array (OpenE × Option (Option (Value × Option Value) × MState)) := Id.run do
          let mut acc := #[]
          for k in ks do
            if let some (c, cex) := byId.get? k then
              if c.st.privateDepth == p.st.privateDepth && c.st.depth == p.st.depth && as.contains c.t then
                acc := acc.push (c, cex)
          acc
        let t0 := topTempsN p.st
        -- Q01: the seams of evalCtor, checker side (CtorRunG's content): every field run once, in order, each starting
        -- with the earlier fields' values pushed as temporaries over the entry's, the prefix (written parameters and
        -- their checks, privately) leaving Ω as it was; the value is the constructor of the fields' values at the
        -- parameters, the type its inductive at them where typed; the temporaries popped at the exit
        if let some (some (v, T?), b) := pex? then
          let vals := fieldRuns.filterMap fun (_, cex) => match cex with | some (some (w, _), _) => some w | _ => none
          let order := fieldRuns.size == as.length && (fieldRuns.toList.zip as).all fun ((c, _), a) => c.t == a
          let temps := (fieldRuns.toList.zipIdx).all fun ((c, _), i) => topTempsN c.st == t0 + i
          let prefixEnv := match fieldRuns[0]? with
            | some (c, _) => envSigE c.st.env == envSigE p.st.env
            | none => true
          -- RULING-82-F9: the value is built from the fields AS THE STACK HOLDS THEM at the tail (a later field's run may
          -- rewrite an earlier field's temporary by a recorded substitution, `TempsAttacks.G1`), i.e. the earlier
          -- temporaries at the last field's exit and the last field's value; as first written it compared the values the
          -- field runs returned (`vals`), violated at `G1`/`G3`
          let stackAtTail : List Value := match fieldRuns.back? with
            | some (_, some (some (wl, _), bx)) =>
              (match bx.env[bx.env.size - 1]? with
                | some fr => fr.temps.toList.drop (fr.temps.size - (as.length - 1))
                | none => []) ++ [wl]
            | _ => []
          let valOk := match v with
            | .ind ty' c' _ ps ws => ty' == cty && c' == cc && ws.length == vals.size &&
                ws == (if as.isEmpty then [] else stackAtTail) &&
                (match T? with | some T => T == .tInd cty ps | none => p.own != some true)
            | _ => false
          let exitTemps := topTempsN b == t0
          let bad := !order || !temps || !prefixEnv || !valOk || !exitTemps
          tab := noteC tab "Q01 CtorRunG (checker side): evalCtor's seams: fields in order over the earlier fields as temporaries, Ω kept by the prefix, the value and type built from them, temporaries popped"
            bad (clsOf pg "own") w (exs s!"order {order} temps {temps} prefixEnv {prefixEnv} value {valOk} exitTemps {exitTemps}: {clip v.pp 80} : {T?.map (clip ·.pp 60)}")
          -- lead121 (Q01l, GATING): the restated `CtorTailG`'s added premise `∀ w ∈ ws, Machine.LF w`, at the fields AS THE
          -- STACK HOLDS THEM at the tail (`stackAtTail`, Q01's), a checker Boolean
          if !as.isEmpty && stackAtTail.length == as.length then
            tab := noteC tab "Q01l CtorTailG's premise LF: every field as the stack holds it at the tail holds no loan and no mark"
              (stackAtTail.any (·.hasLoanOrMark)) (clsOf pg "own") w (exs s!"{stackAtTail.filter (·.hasLoanOrMark) |>.take 2 |>.map (clip ·.pp 60)}")
          -- Q11 (EvalKeepsTempsG, RESTATED on RULING-82-F9; first stated RULING-81-STOP, FALSE as first stated at
          -- `TempsAttacks.G1`/`G3`: a later field's [Split] GENERALISES a neutral an earlier field's temporary holds, record in
          -- `neutrals`): the fact's checker shadow. At each field's run, the temporaries it started over are at its exit in
          -- EXACTLY the same number (the frame's count is the start's), each the same value, or rewritten only by a
          -- substitution the run RECORDED (a new `refs`/`etaRefs` record of an unknown the old value names, or a new
          -- `neutrals` record whose unknown the new value names), with the same held label (borrow or not, and which).
          -- Q11b reports the rewritten ones
          for ((c, cex), j) in fieldRuns.toList.zipIdx do
            if let some (some _, bx) := cex then
              let before := match c.st.env[c.st.env.size - 1]? with | some fr => fr.temps.toList | none => []
              let after := match bx.env[bx.env.size - 1]? with | some fr => fr.temps.toList | none => []
              let newRef (σ : Nat) : Bool := (bx.refs.any (·.1 == σ) && !c.st.refs.any (·.1 == σ)) ||
                (bx.etaRefs.any (·.1 == σ) && !c.st.etaRefs.any (·.1 == σ))
              let newGen (σ : Nat) : Bool := bx.neutrals.any (·.2 == σ) && !c.st.neutrals.any (·.2 == σ)
              let held : Value → Option Nat := fun | .borrow l _ => some l | _ => none
              let badK := before.length != after.length || (before.zip after).any fun (x, y) =>
                !(x == y) && (held x != held y || !((List.range bx.absTy.size).any fun σ =>
                  (x.hasAbs σ && newRef σ) || (y.hasAbs σ && newGen σ)))
              let changed := (before.zip after).any fun (x, y) => !(x == y)
              tab := noteC tab "Q11 (report: F9 DELETED by lead88, the twelfth change) EvalKeepsTempsG (restated, RULING-82-F9): a field's run keeps the temporaries it started over in exact number, each equal or rewritten only by a recorded substitution (refs/etaRefs/neutrals), same held label"
                badK (clsOf pg "own") w (exs s!"field {j}")
              tab := noteC tab "Q11b (report) a field's run rewrote a temporary it started over (by a recorded substitution)" changed
                (clsOf pg "own") w (exs s!"field {j}")
          -- Q02: the hint each field run is handed (CtorFieldHintG's checker side): where present, a clean TYPE below
          -- the counter at the field's entry
          for (c, _) in fieldRuns do
            if let some H := c.hg.1 then
              tab := noteC tab "Q02 CtorFieldHintG (checker side): a field's hint is a clean type below the counter"
                (!tyCleanE c.st.absTy.size H) (clsOf pg "own") w (exs s!"hint {clip H.pp 80}")
          -- Q06 (report): an unchecked constructor run with a field whose value is the proof token, and whether that field
          -- was handed a hint (the seam where a field is not hint-independent)
          if p.own == some false then
            for (c, cex) in fieldRuns do
              if let some (some (fv, _), _) := cex then
                if fv matches .proof then
                  tab := noteC tab "Q06 (report) an unchecked constructor's field holding ⋆" true
                    s!"hint {c.hg.1.isSome} | field {former c.t}" w (exs s!"field {clip (c.t.pp []) 60}")
          -- Q08, Q09 (OldTyKeptM's two constructor clauses, until the landing CtorOldTyKeptM; RULING-81-L1): the prefix and each field's private hint computation, re-run from the
          -- recorded states (deterministic), leave the OLD entries of the table of unknowns' types as they are (and Q08b/Q09b,
          -- reports: a new unknown an old entry names, unreferenced)
          if let some ((d, sol₀, _), sF) := runT' (ctorHeadE 1000 (p.own == some true) cty cc ch pts as p.hg.1) p.st then
            let (chH, _, unH) := oldEntries p.st sF
            tab := noteC tab "Q08 OldTyKeptM (ctorHead): the constructor's prefix leaves the old entries of the unknowns' types"
              (!chH.isEmpty) (clsOf pg "own") w (exs s!"changed {chH.take 4}")
            tab := noteC tab "Q08b (report) ctorHead: a new unknown an old entry names, unreferenced" (!unH.isEmpty)
              (clsOf pg "own") w (exs s!"{unH.take 4}")
            -- Q10 (CtorAlign's bound, RULING-81-L1b): every known parameter value names only the state's unknowns and labels,
            -- seen by re-running the prefix (`sol₀` at its exit) and each field's parameter step (`sol` at the field's exit)
            let solBad (sl : Array (Option Value)) (stX : MState) : Bool :=
              sl.toList.any fun o => match o with
                -- lead82: every loan the value's MEANING reads (`anyAtom`, closures' recorded readings included), not only
                -- `Value.loans` (which skips them): what the alignment's move across an extension needs (`meanV_congr`)
                | some pv => absAbove stX.absTy.size pv || pv.loans.any (· ≥ stX.nextLoan) ||
                    pv.anyAtom (fun a => match a with | .loan l => decide (l ≥ stX.nextLoan) | _ => false)
                | none => false
            tab := noteC tab "Q10 CtorAlign's bound: a known parameter names only the state's unknowns and labels (after the prefix)"
              (solBad sol₀ sF) (clsOf pg "own") w (exs "")
            let mut stI := sF
            let mut solI := sol₀
            let mut earlier : List Value := []
            -- lead125 (CS09): a parameter solved from a field at all, and from a field whose value is the token through its
            -- wrappers (`tokThru`), with the first such example
            let mut csAny := false
            let mut csTok : Option String := none
            for ((c, cex), j) in fieldRuns.toList.zipIdx do
              if let some (hv, sH) := runT' (ctorHintRunE 1000 (p.own == some true) d solI cc j earlier c.t) stI then
                let (chI, _, unI) := oldEntries stI sH
                tab := noteC tab "Q09 OldTyKeptM (ctorHintRun): a field's private hint computation leaves the old entries of the unknowns' types"
                  (!chI.isEmpty) (clsOf pg "own") w (exs s!"field {j}: changed {chI.take 4}")
                tab := noteC tab "Q09b (report) ctorHintRun: a new unknown an old entry names, unreferenced" (!unI.isEmpty)
                  (clsOf pg "own") w (exs s!"field {j}: {unI.take 4}")
                tab := noteC tab "Q09c (report) ctorHintRun re-run: the hint is the one the field run was handed" (hv != c.hg.1)
                  (clsOf pg "own") w (exs s!"field {j}")
              -- HO00 to HO02 (lead85, job 1 (a)): an unchecked field handed no hint, where the reference hands the field's
              -- declared type (the TYPED checker's `ctorHintRun`, re-run from the same state)
              -- (only at an argument form: elsewhere the reference hands none too; where the typed hint is none, the
              -- parameters its type reads are unsolved, and the reference's `fieldHintR` is `err` too)
              if p.own == some false && c.hg.1.isNone &&
                  (c.t matches .ctor .. | .val _ | .prim "rewrite" _ | .prim "rewriteR" _) then
                if let some (some (_, Tf), _) := cex then
                  let H? := (runT' (ctorHintRunE 1000 true d solI cc j earlier c.t) stI).bind (·.1)
                  if H?.isSome then
                    tab := hoTest tab (clsOf pg "own") w (exs s!"field {j}") "a constructor's field" stI c.t Tf H?
              match cex with
              | some (some (fv, Tf), b) =>
                let FT := ((d.ctors[cc]?).bind (·.2[j]?)).map (·.2) |>.getD (.val .unit)
                let solN := match runT' (ctorSolStepE 1000 d.params.length FT Tf solI) b with
                  | some (sol', _) => sol' | none => solI
                -- lead125 (CS09): the parameters this field's step solved (unknown before it, known after)
                let fromHere := (List.range solN.size).filter fun k => (solI[k]?.join).isNone && (solN[k]?.join).isSome
                if !fromHere.isEmpty then
                  csAny := true
                  if tokThruS fv && csTok.isNone then
                    csTok := some s!"{cty}.{cc} field {j}: parameters {fromHere} solved from {clip fv.pp 40} : {Tf.map (clip ·.pp 40)}"
                solI := solN
                tab := noteC tab "Q10 CtorAlign's bound: a known parameter names only the state's unknowns and labels (after a field)"
                  (solBad solI b) (clsOf pg "own") w (exs s!"field {j}")
                stI := withFlight b (some (fv, Tf))
                earlier := earlier ++ [fv]
              | _ => break
            -- lead125 (CS09, REPORT; CtorSolG's repair, OPEN.md row 154): at a constructor run that is NOT type-checking,
            -- among the runs where some parameter is solved FROM A FIELD (not from the written parameters or the hint: those
            -- are known after the prefix), the runs where it is solved from a field whose value is the token seen through a
            -- borrow or global loan (`tokThru`): flagged; by covered (GATED) / private, and under an erasure boundary or not
            if p.own == some false && csAny then
              tab := noteC tab "CS09 (report) an unchecked constructor run: a parameter solved from a field holding ⋆ (tokThru), among the runs solving one from a field"
                csTok.isSome (clsOf pg (if p.st.erasedDepth > 0 then "under erasure" else "not under erasure")) w
                (exs (csTok.getD ""))
          -- Q04 (CtorFieldKindT, RESTATED by lead88 about the returned TYPES): at a typed run, a field whose returned type
          -- is a borrow type is declared a borrow type
          if p.own == some true then
            if let some d := b.inds.find? (·.name == cty) then
              for ((c, cex), j) in fieldRuns.toList.zipIdx do
                if let some (some (fv, Tf), _) := cex then
                  if Tf matches some (.tRef _) then
                    let isRef := match ((d.ctors[cc]?).bind (·.2[j]?)).map (·.2) with | some (.ref _) => true | _ => false
                    tab := noteC tab "Q04 CtorFieldKindT (restated): at a typed constructor a field's returned type is a borrow type only at a field declared a borrow"
                      (!isRef) (clsOf pg "own") w (exs s!"field {j}: {clip fv.pp 60}; term {clip (c.t.pp []) 60}")
          -- Q05 (CtorSolG's lean): at an untyped run whose parameters are neither written nor the hint's, every field run
          -- returns its type
          if p.own == some false && pts.isEmpty then
            if let some d := p.st.inds.find? (·.name == cty) then
              let hintRec := match p.hg.1 with
                | some (.tInd m ps) => m == cty && ps.length == d.params.length | _ => false
              if 0 < d.params.length && !hintRec then
                for (c, cex) in fieldRuns do
                  if let some (some (_, Tf), _) := cex then
                    tab := noteC tab "Q05 CtorSolG's lean: an untyped constructor's wanted field run returns its type" Tf.isNone
                      (clsOf pg "own") w (exs s!"field {clip (c.t.pp []) 60}")
          -- Q03: the value built names a data declaration of the state (no proof's) and records all its parameters
          match v with
          | .ind ty' _ _ ps _ =>
            let ok := match b.inds.find? (·.name == ty') with
              | some d => d.sort != 0 && ps.length == d.params.length && ty' != "Nat"
              | none => false
            tab := noteC tab "Q03 CtorBuildG (checker side): the value built is a constructor of a declared data type with all its parameters"
              (!ok) (clsOf pg "own") w (exs s!"{clip v.pp 80}")
          | _ => pure ()
    -- the run's own facts (not at a seam)
    -- lead83, task 1 (a): the borrow `&p` at every covered run, cut at the seams of `evalCore`'s `.borrow` clause by
    -- re-running the checker's own functions from the recorded entry (deterministic): the type part, the access (path,
    -- inside), the lend (`borrowPlace` after its access), the push, D112's invalidation (`openWrite`), the pop
    if pg && p.own.isSome then
      if let .borrow bp := p.t then
        let typed := p.own == some true
        let erS := match declOfAt p.st p.t with | some d => if d.isProof then "erased" else "unerased" | none => "no reading"
        let shape := if placeDirectE bp then (match bp with | .var _ => "var" | _ => "below a var") else "projection"
        tab := noteC tab "A00 (report) borrow: covered runs by class (flags of &p, of p)" true
          s!"{ownStr p.own} | {erS} | {shape} | flags& {flagsAt p.st p.t} | flags p {flagsAt p.st (.place bp)} | erased depth {decide (p.st.erasedDepth > 0)} | want {p.st.wantTy}" w (exs "")
        if let some (some (v, T?), b) := pex? then
          if placeDirectE bp then
            let stC := coreEntryE p.st typed p.t
            let n := 1000
            let a01 := "A01 BorrowInvD (checker side): the borrow's seams re-run from the entry reproduce the recorded run"
            match runT' (borTyPartE n typed stC.wantHere bp) stC with
            | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the type part fails")
            | some (T1, st1) =>
              let ended (a c : MState) := (liveLabels a.env).filter (!(liveLabels c.env).contains ·)
              tab := noteC tab "A02 (report) borrow: the type part's effect" true
                s!"{ownStr p.own} | Ω {if envSigE st1.env == envSigE stC.env then "same" else "changed"} | unknowns +{st1.absTy.size - stC.absTy.size} | ended {(ended stC st1).length} | T {T1.isSome}" w (exs "")
              match runT' (accessPath n bp) st1 with
              | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "accessPath fails")
              | some (_, stP) =>
              match runT' (accessInside n bp) stP with
              | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "accessInside fails")
              | some (_, stI) =>
              match runT' (borLendE bp) stI with
              | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the lend fails")
              | some (bv, stB) =>
              -- I01 (OpenWriteFoldG, RULING-83-1 (b)): at the state openWrite runs from (the borrow pushed)
              if let some (_, stPush) := runT' (pushTemp bv (T1.map .tRef) "borrow") stB then
                if let some (ok, k, wrote) := owAgreeE (n - 1) bp stPush then
                  tab := noteC tab "I01 OpenWriteFoldG (at a borrow): openWrite is the loop over the invalidation decision's answer" (!ok)
                    (clsOf pg "own") w (exs s!"places {k}, wrote {wrote}")
                  tab := noteC tab "I01b (report) at a borrow: the decision's answer non-empty / openWrite wrote" (k > 0 || wrote)
                    s!"{ownStr p.own} | places {k} | wrote {wrote}" w (exs "")
              -- lead83, RULING-83-2: the bundle's checker-side rows at the borrow, each with its coverage of the runs where
              -- the access ends a borrow and where the invalidation writes (C01)
              let eA := !(liveLabels st1.env).all (liveLabels stI.env).contains
              let oW := match runT' (do pushTemp bv (T1.map .tRef) "borrow"; openWrite n bp) stB with
                | some (_, sx) => envSigE sx.env != envSigE (match runT' (pushTemp bv (T1.map .tRef) "borrow") stB with
                    | some (_, y) => y.env | none => sx.env)
                | none => false
              let cov (f : String) (t : Std.HashMap String CStat) := noteC t "BC01 (report) the bundle's rows at a borrow: access ended a borrow / open wrote" true
                s!"{f} | access ended {eA} | open wrote {oW}" w (exs "")
              tab := cov "A01 BorrowInvD" tab
              if let some (pos, _) := runT' (varPos bp.steps.1) st1 then
                -- AG1 (AccessG's checker side): every live label reached at the place at the start is ended, and none is
                -- reached at the end (the fixpoint)
                let r0 := reachedE st1.env pos bp.steps.2 false
                let ok := r0.all (!(liveLabels stI.env).contains ·) && (reachedE stI.env pos bp.steps.2 false).isEmpty
                tab := noteC tab "AG1 AccessG (checker side): the access ends every borrow reached at the place, and leaves none reached"
                  (!ok) (clsOf pg "own") w (exs s!"reached at start {r0}, live after {liveLabels stI.env}")
                tab := cov "AG1 AccessG" tab
                -- L01 (BorrowLendG's checker side): the content lent holds no live loan (and none at all in an erased
                -- position), and after the lend and the push the new label is lent at the place alone, one plain site
                let l := stI.nextLoan
                let cv := match bv with | .borrow _ c => c | c => c
                let sitesOk := match runT' (pushTemp bv (T1.map .tRef) "borrow") stB with
                  | some (_, sP) => (envSitesOf sP.env l).map (fun x => (x.pos, pathKey x.path, x.fill)) == [(pos, pathKey bp.steps.2, false)]
                  | none => false
                let ok := (liveIn stI.env cv.loans).isEmpty && (stI.erasedDepth == 0 || cv.loans.isEmpty) && sitesOk &&
                  bv == .borrow l cv
                tab := noteC tab "BL01 BorrowLendG (checker side): the content lent holds no live loan; the new label is lent at the place alone"
                  (!ok) (clsOf pg "own") w (exs s!"sites {sitesOk}, loans {cv.loans}")
                tab := cov "BL01 BorrowLendG" tab
                -- BI02 (lead142, gating): `BorrowInvD`'s conjuncts added by lead141 (OPEN.md row 162): the content
                -- borrowed holds no loan, no mark and no borrow
                tab := noteC tab "BI02 BorrowInvD (checker side): the content borrowed holds no loan, no mark and no borrow"
                  (cv.hasLoanOrMark || cv.hasBorrow) (clsOf pg "own") w (exs s!"{clip cv.pp 80}")
                tab := cov "BI02 BorrowInvD" tab
              if let some (_, stPush) := runT' (pushTemp bv (T1.map .tRef) "borrow") stB then
                tab := cov "I01 OpenWriteFoldG" tab
                if let some (o1, o2, o3, k) := openLeansE (n - 1) bp stPush then
                  tab := noteC tab "BO01 OpenStepG's lean: no live label on the path of an invalidated place" (!o1) (clsOf pg "own") w (exs s!"at a borrow, {k} places")
                  tab := noteC tab "BO02 OpenStepG's lean: an invalidated proof field holds no loan and no mark" (!o2) (clsOf pg "own") w (exs s!"at a borrow, {k} places")
                  tab := noteC tab "BO03 OpenStepG (checker side): openWrite moves out the existing invalidated places, ending exactly the borrows reached inside its leaves" (!o3) (clsOf pg "own") w (exs s!"at a borrow, {k} places")
                  tab := noteC tab "BO04 (report) an invalidated place reached through * of a declaration with several constructors" (k ≥ 1000) s!"{ownStr p.own} | at a borrow" w (exs "")
                  if let some (okc, kc) := coverE (n - 1) bp stPush then
                    tab := noteC tab "LK01 LentOkG's lean (D112's coverage, checker side): a dependent sibling not invalidated holds a value typed by its content" (!okc) (clsOf pg "own") w (exs s!"{kc} siblings")
                    tab := noteC tab "LK01b (report) a dependent sibling not invalidated exists" (kc > 0) s!"{ownStr p.own}" w (exs "")
                  tab := cov "BO01-BO03 OpenStepG" tab
              match runT' (do pushTemp bv (T1.map .tRef) "borrow"; openWrite n bp; popTemp) stB with
              | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "push/open/pop fails")
              | some (vF, stF) =>
                let same := vF == v && vF == bv && T1.map .tRef == T? && envSigE stF.env == envSigE b.env &&
                  stF.nextLoan == b.nextLoan && stF.absTy.size == b.absTy.size
                tab := noteC tab a01 (!same) (clsOf pg "own") w
                  (exs s!"value {vF == v} type {T1.map .tRef == T?} Ω {envSigE stF.env == envSigE b.env} loans {stF.nextLoan == b.nextLoan} unknowns {stF.absTy.size == b.absTy.size}")
                let eP := ended st1 stP
                let eI := ended stP stI
                let eO := ended stB stF
                tab := noteC tab "A03 (report) borrow: borrows ended, by phase (path, inside, D112's open)" true
                  s!"{ownStr p.own} | path {eP.length} | inside {eI.length} | open {eO.length} | Ω by the access {if envSigE stI.env == envSigE st1.env then "same" else "changed"} | unknowns by the access +{stI.absTy.size - st1.absTy.size}"
                  w (exs s!"path {eP} inside {eI} open {eO}; live at entry {liveLabels stC.env}")
                let cv := match bv with | .borrow _ c => c | c => c
                tab := noteC tab "A04 (report) borrow: the path and the content lent" true
                  s!"{ownStr p.own} | {pathShapeE bp.steps.2} | {valKind cv none}" w (exs "")
                tab := noteC tab "A05 (report) borrow: D112's invalidation (openWrite) changed Ω" (envSigE stF.env != envSigE stB.env)
                  s!"{ownStr p.own} | {pathShapeE bp.steps.2}" w (exs s!"ended {eO}; changed {((posVals stB.env).filter (fun (q, x) => !(posVals stF.env).contains (q, x))).map (fun (q, x) => s!"{posName stB.env q}: {clip x.pp 60} -> {((posVals stF.env).find? (fun (y : Pos × Value) => y.1 == q)).map (fun (y : Pos × Value) => clip y.2.pp 60)}")}")
    -- I02 (OpenWriteFoldG at a write, RULING-83-1 (b)): the state `openWrite` runs from, rebuilt from the value's run
    -- (its recorded exit, the value pushed, `assignPlace`); I02r reports where the rebuilt run is not the recorded one
    if pg && p.own.isSome then
      if let .assign ap u := p.t then
        if let some (some _, b) := pex? then
          for k in ks do
            if let some (c, some (some (wv, wT), sV)) := byId.get? k then
              if c.t == u && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth then
                if let some (_, stW) := runT' (do pushTemp wv wT "assignPlace"; assignPlace 1000 ap) sV then
                  let rebuilt := match runT' (openWrite 1000 ap) stW with
                    | some (_, sx) => envSigE sx.env == envSigE b.env
                    | none => false
                  tab := noteC tab "I02r (report) at a write: the rebuilt state's openWrite is not the recorded exit" (!rebuilt)
                    s!"{ownStr p.own} | {pathShapeE ap.steps.2}" w (exs "")
                  if let some (o1, o2, o3, k) := openLeansE 999 ap stW then
                    tab := noteC tab "BO01 OpenStepG's lean: no live label on the path of an invalidated place" (!o1) (clsOf pg "own") w (exs s!"at a write, {k} places")
                    tab := noteC tab "BO02 OpenStepG's lean: an invalidated proof field holds no loan and no mark" (!o2) (clsOf pg "own") w (exs s!"at a write, {k} places")
                    tab := noteC tab "BO03 OpenStepG (checker side): openWrite moves out the existing invalidated places, ending exactly the borrows reached inside its leaves" (!o3) (clsOf pg "own") w (exs s!"at a write, {k} places")
                    tab := noteC tab "BO04 (report) an invalidated place reached through * of a declaration with several constructors" (k ≥ 1000) s!"{ownStr p.own} | at a write" w (exs "")
                    if let some (okc, kc) := coverE 999 ap stW then
                      tab := noteC tab "LK01 LentOkG's lean (D112's coverage, checker side): a dependent sibling not invalidated holds a value typed by its content" (!okc) (clsOf pg "own") w (exs s!"{kc} siblings")
                      tab := noteC tab "LK01b (report) a dependent sibling not invalidated exists" (kc > 0) s!"{ownStr p.own}" w (exs "")
                  if let some (ok, kk, wrote) := owAgreeE 999 ap stW then
                    tab := noteC tab "I02 OpenWriteFoldG (at a write): openWrite is the loop over the invalidation decision's answer" (!ok)
                      (clsOf pg "own") w (exs s!"places {kk}, wrote {wrote}, rebuilt {rebuilt}")
                    tab := noteC tab "I02b (report) at a write: the decision's answer non-empty / openWrite wrote" (kk > 0 || wrote)
                      s!"{ownStr p.own} | places {kk} | wrote {wrote} | rebuilt {rebuilt}" w (exs "")
    -- MI00 (lead85, RULING-85-8, report): the match on an inductive NOT at tail (an evaluation, not a tail check) at every
    -- covered run, cut for its derivation: the scrutinee's path (re-run at the core's entry: [Proj] first; by type on a
    -- proof; else the content after the access: a constructor value, an unknown, a neutral), one constructor or several,
    -- the arm runs recorded at the match's depth, what the entry does (labels lent or ended between the match's entry and
    -- its first arm's), what the join does (labels ended and the frame's bindings changed between the last arm's exit and
    -- the match's exit), a borrow in flight across the join (the arm's value), and a closed-off result (a sealed program)
    if pg && p.own.isSome then
      if let .matchInd mq mty marms := p.t then
        let typed := p.own == some true
        let stC := coreEntryE p.st typed p.t
        let nC := match p.st.inds.find? (·.name == mty) with | some d => if d.ctors.length == 1 then "one ctor" else "several" | none => "no decl"
        let probe : M String := do
          if (← projIn 1000 mq).isSome then return "[Proj] scrutinee"
          if ← byTypeMatch mty marms then return "by type (a proof)"
          accessPath 1000 mq
          accessNeutralHead 1000 mq
          let v ← matchContent mq
          return match v with
            | .ind .. => "a constructor value" | .abs _ => (if typed then "an unknown (η or split)" else "an unknown (stuck)")
            | .sealed _ | .loan _ => (if typed then "a neutral (generalised)" else "a neutral (stuck)") | _ => "other"
        let path := match runT' probe stC with | some (x, _) => x | none => "the probe fails"
        let armKids := ks.toList.filterMap fun kk => match byId.get? kk with
          | some (cc, cex) => if cc.st.depth == p.st.depth && cc.st.privateDepth == p.st.privateDepth &&
              marms.any (fun (_, a) => a == cc.t) then some (cc, cex) else none
          | none => none
        let lab0 := liveLabels p.st.env
        let entryS := match armKids.head? with
          | some (c0, _) =>
            let lab1 := liveLabels c0.st.env
            s!"entry lends {lab1.any (!lab0.contains ·)} ends {lab0.any (!lab1.contains ·)}"
          | none => "no arm run"
        let (joinS, flightS, closedS) := match pex?, armKids.getLast? with
          | some (some (v, _), b), some (_, some (some (av, _), ab)) =>
            let la := liveLabels ab.env
            let lb := liveLabels b.env
            (s!"join ends {la.any (!lb.contains ·)} rebinds {envSigE (ab.env.extract 0 (ab.env.size - 0)) != envSigE b.env}",
             s!"in flight {av.isBorrow}", s!"closed off {v matches .sealed _}")
          | some (some (v, _), _), _ => ("no arm exit", "", s!"closed off {v matches .sealed _}")
          | _, _ => ("failed", "", "")
        tab := noteC tab "MI00 (report) the match on an inductive not at tail: run | constructors | the scrutinee's path | arms run | entry | join | in flight | closed off" true
          s!"{ownStr p.own} | {nC} | {path} | arms {armKids.length} | {entryS} | {joinS} | {flightS} | {closedS}" w (exs "")
        -- MI01 (lead86, RULING-86-1, gating): `MatchOneInvD`'s shadow (the inversion is PROVED by unfolding,
        -- `Machine.matchOneInvD`): at a successful one-constructor match whose scrutinee holds a constructor value after the
        -- access, exactly one arm run at the match's depth, and the match has exactly one arm (D146)
        if nC == "one ctor" && path == "a constructor value" then
          if let some (some _, _) := pex? then
            tab := noteC tab "MI01 MatchOneInvD's shadow: a one-constructor match on a constructor value runs exactly one arm at its depth, its one arm"
              (!(armKids.length == 1 && marms.length == 1)) (clsOf pg "own") w (exs s!"arms run {armKids.length}, arms {marms.length}")
        -- MI02 (lead86, part 2, report: the cut of SEVERAL constructors on a constructor value): the declared type a
        -- borrow (`joinEnds` lends) or not; the join's drops (the entry-time `staticJoin` at the arm's entry) empty or
        -- not; where not, whether the value popped after the drops is the arm's value (the waiting value unchanged)
        -- merge1 (R8, D183): rows EN01, EN02, EN01b (`MatchEntryG`'s checker side, `EntryKeepsG`, at `blockEntry`) DELETED
        if nC == "several" && path == "a constructor value" then
          if let some (some (mv, _), _) := pex? then
            let isRefD := match declOfAt p.st p.t with | some (.ref _) => true | _ => false
            match armKids.getLast? with
            | some (c0, some (some (av, aT), ab)) =>
              let dropsS := match runT' (staticJoin 1000 p.t) c0.st with
                | some ((drops, _), _) =>
                  if drops.isEmpty then "drops none" else
                    let dr : M Value := do
                      pushTemp av aT "joinDrop"
                      for q in drops do dropAtJoin 1000 (← movedPlace 1000 q)
                      popTemp
                    match runT' dr ab with
                    | some (v₂, _) => s!"drops {drops.length} | popped {if v₂ == av then "same" else "CHANGED"}"
                    | none => "drops fail"
                | none => "staticJoin fails"
              tab := noteC tab "MI02 (report) several constructors on a constructor value: declared borrow | drops | popped value | match value is the arm's"
                true s!"{ownStr p.own} | declared ref {isRefD} | {dropsS} | out same {mv == av}" w (exs "")
            | _ =>
              tab := noteC tab "MI02 (report) several constructors on a constructor value: declared borrow | drops | popped value | match value is the arm's"
                true s!"{ownStr p.own} | declared ref {isRefD} | no arm exit" w (exs "")
        -- merge1 (R8, D183): rows EN03 (`MatchEntryG`'s captures), JM00 (the join's path), JM01 (`MarkKeepsG`), JM02
        -- (`QuietMarkReservedG`), JM03 (`JoinMarkG`), JL01 (`LendKeepsG`), JL02 (`QuietLendResultG`) DELETED with
        -- `blockEntry` and `joinEnds`' marking and lending (`markReserved`, `lendResult`)
        -- MI03 (lead91, job 2, report): the unknown and the neutral scrutinee cut in the UNIFORM form (by `scrutType`'s
        -- declaration, not the name), re-run at the core's entry: an unknown of a one-constructor declaration refined in
        -- place (its η record already made or fresh), the match re-entered (its access then: a constructor value?); at
        -- several, split and closed off; a neutral already recorded (substituted, re-entered) or generalised; and whether
        -- a WAITING temporary (Ω's temporaries) mentions the unknown or holds the neutral (the twelfth change's clause there)
        if path == "an unknown (η or split)" || path == "a neutral (generalised)" then
          let typedU := p.own == some true
          let stCU := coreEntryE p.st typedU p.t
          let preU : M Unit := do abstractMatchCheck mq mty; accessPath 1000 mq; accessNeutralHead 1000 mq
          if let some (_, stA) := runT' preU stCU then
            let waitsOn (st : MState) (q : Value → Bool) : Bool :=
              st.env.toList.any fun fr => fr.temps.toList.any q
            let reAcc : M Value := do accessPath 1000 mq; accessNeutralHead 1000 mq; matchContent mq
            let cut : String := match ((runT' (matchContent mq) stA).map (·.1) : Option Value) with
              | some (.abs σ) =>
                match runT' (scrutType 1000 mq mty) stA with
                | some ((d, ps), stS) =>
                  if d.ctors.length == 1 then
                    let recd := (stS.etaRefs.lookup σ).isSome
                    let wt := waitsOn stS fun v => v.anyAtom (· == .abs σ)
                    match runT' (etaInPlace 1000 σ d ps) stS with
                    | some (_, stE) =>
                      let after := match ((runT' reAcc stE).map (·.1) : Option Value) with
                        | some (.ind ..) => "re-entry on a constructor value" | some _ => "re-entry on another content"
                        | none => "re-entry's access fails"
                      s!"unknown | one ctor (scrutType) | η {if recd then "recorded" else "fresh"} | {after} | waiting mentions σ {wt}"
                    | none => "unknown | one ctor (scrutType) | η fails"
                  else s!"unknown | several (scrutType) | split closed off | name one ctor {nC == "one ctor"}"
                | none => "unknown | scrutType fails"
              | some v@(.sealed _) | some v@(.loan _) =>
                let wt := waitsOn stA fun w => w == v || w.anyAtom (· == v)
                let recd := match runT' (recordedNeutral v) stA with | some (some _, _) => "recorded" | _ => "generalised"
                let dS := match runT' (scrutType 1000 mq mty) stA with
                  | some ((d, _), _) => if d.ctors.length == 1 then "one ctor (scrutType)" else "several (scrutType): split closed off"
                  | none => "scrutType fails"
                s!"neutral | {recd} | {dS} | waiting holds it {wt}"
              | _ => "other content"
            tab := noteC tab "MI03 (report) the unknown and the neutral scrutinee, by scrutType's declaration: what the checker does"
              true s!"{ownStr p.own} | {cut}" w (exs "")
            -- MI04 (lead91, RULING-91-3 (3), gating): `EtaReaccessG`: after the η in place (an unknown, `scrutType`'s
            -- declaration of one constructor), the match's access ends at a constructor value (a failing access is outside
            -- the fact's premise)
            if let some (.abs σ) := ((runT' (matchContent mq) stA).map (·.1) : Option Value) then
              if let some ((d, ps), stS) := runT' (scrutType 1000 mq mty) stA then
                if d.ctors.length == 1 then
                  if let some (_, stE) := runT' (etaInPlace 1000 σ d ps) stS then
                    let reAcc4 : M Value := do
                      abstractMatchCheck mq mty; accessPath 1000 mq; accessNeutralHead 1000 mq; matchContent mq
                    let ok := match ((runT' reAcc4 stE).map (·.1) : Option Value) with
                      | some (.ind ..) => true | none => true | _ => false
                    tab := noteC tab "MI04 EtaReaccessG: after the η in place, the match's access ends at a constructor value"
                      (!ok) (clsOf pg "own") w (exs "")
    -- PJ00, PJ01 (lead85, job 3 (a), reports): a read, borrow or write through a positional projection at every covered run.
    -- The checker runs it as the one-constructor match `projIn`/`projStep` name (`evalCore`: `evalMatchInd q n [(h, k p')]`);
    -- the reference resolves `q.i` on the meaning (`Sem.step (.proj i)`). Re-run at the core's entry: the match's path
    -- (by type on a proof; else the scrutinee's content after the access: a constructor value, an unknown ([Split]), a
    -- neutral (generalised)), the arm runs recorded, the table's flags of the term against the match's
    if pg && p.own.isSome then
      if let some (pl, k) := p.t.placeOperand? then
        if !placeDirectE pl then
          let typed := p.own == some true
          let stC := coreEntryE p.st typed p.t
          let kindS := match p.t with | .place _ => "read" | .borrow _ => "borrow" | _ => "write"
          let erS := match declOfAt p.st p.t with | some d => if d.isProof then "erased" else "unerased" | none => "no reading"
          -- PJ02 (lead85, RULING-85-6 (i)): the table's reading of the projected parent (`placeDecl`, what the reference could
          -- take the match from) against the checker's choice (`projIn`/`projMatch`, from the parent's STORED type)
          let readName (q : Place) : String := match runT' (withLive true (placeDecl 1000 [] q)) stC with
            | some (.ind n _, _) => s!"ind {n}"
            | some (.alt ds, _) => s!"alt {ds.length}"
            | some (.prop, _) => "prop" | some (.other, _) => "other" | some (.ref _, _) => "ref"
            | some (_, _) => "else" | none => "fails"
          let probe : M (Option (String × Term × Place)) := do
            let some st ← projIn 1000 pl | return some ("no [Proj]: a step .0 into a number (its predecessor, D81)", .place pl, pl)
            let (q, n, h, p') ← projStep 1000 st
            if ← byTypeMatch n [(h, k p')] then return some ("by type (a proof)", .matchInd q n [(h, k p')], q)
            accessPath 1000 q
            accessNeutralHead 1000 q
            let v ← matchContent q
            let c := match v with
              | .ind .. => "a constructor value" | .abs _ => "an unknown ([Split])" | .sealed _ => "a sealed program (neutral)"
              | .loan _ => "a loan (neutral)" | .proof => "⋆" | _ => "other"
            return some (c, .matchInd q n [(h, k p')], q)
          match runT' probe stC with
          | some (some (c, mt, q), _) =>
            let arms := ks.toList.filter fun kk => match byId.get? kk with
              | some (cc, _) => cc.st.depth == p.st.depth && (match mt with | .matchInd _ _ [(_, a)] => cc.t == a | _ => false)
              | none => false
            let thruD := q.steps.2.any (· matches .deref)
            let nested := match pl with | .proj _ q' => !placeDirectE q' | _ => true
            tab := noteC tab "PJ00 (report) a projection at a covered run: the checker's one-constructor match (kind | run | erased | the scrutinee | q through * | arm runs recorded)" true
              s!"{kindS} | {ownStr p.own} | {erS} | {c} | * {thruD} | arms {arms.length}" w (exs "")
            let rd := readName q
            let chk := match mt with | .matchInd _ n _ => s!"ind {n}" | _ => "no [Proj]"
            tab := noteC tab "PJ02 (report) a projection: the table's reading of the parent does not name the checker's one-constructor inductive (or, at no [Proj], names one)"
              (if chk == "no [Proj]" then rd.startsWith "ind" else rd != chk) s!"{kindS} | {c} | checker {if chk == "no [Proj]" then chk else "ind"} | reading {rd.takeWhile (· != ' ')}" w
              (exs s!"checker {chk}, reading {rd}; parent {clip ((Term.place q).pp []) 60}")
            tab := noteC tab "PJ01 (report) a projection: the table's flags of the term differ from the match's (the reference's erasure of k(q.i) against of the match)"
              (flagsAt p.st p.t != flagsAt p.st mt) s!"{kindS} | {ownStr p.own} | nested {nested}" w (exs s!"{flagsAt p.st p.t} vs {flagsAt p.st mt}")
          | _ =>
            tab := noteC tab "PJ00 (report) a projection at a covered run: the checker's one-constructor match (kind | run | erased | the scrutinee | q through * | arm runs recorded)"
              true s!"{kindS} | {ownStr p.own} | {erS} | the probe fails" w (exs "")
    -- lead84, task 1 (a): the write through a place at every covered run, cut at the seams of `evalCore`'s `.assign`
    -- clause, re-running the checker's own functions: the prefix from the recorded entry (up to the value's run), the
    -- rest from the value's recorded run (its exit: the push, the check, the access, the old content's end or test, the
    -- pop, the write, D112's invalidation)
    if pg && p.own.isSome then
      if let .assign ap u := p.t then
        let typed := p.own == some true
        let erS := match declOfAt p.st p.t with | some d => if d.isProof then "erased" else "unerased" | none => "no reading"
        let shape := if placeDirectE ap then pathShapeE ap.steps.2 else "projection"
        let a01 := "WA01 AssignInvD (checker side): the write's seams re-run from the entry and the value's run reproduce the recorded run"
        tab := noteC tab "WA00 (report) write: covered runs by class (flags of the write, of the place)" true
          s!"{ownStr p.own} | {erS} | {shape} | flags {flagsAt p.st p.t} | flags p {flagsAt p.st (.place ap)} | u {former u} | erased depth {decide (p.st.erasedDepth > 0)}" w (exs "")
        if let some (some _, b) := pex? then
          if placeDirectE ap then
            let stC := coreEntryE p.st typed p.t
            let n := 1000
            match runT' (asgPrefixE n typed ap u) stC with
            | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the prefix fails")
            | some ((some _, _, _, _, _, _), stL) =>
              let same := envSigE stL.env == envSigE b.env && stL.nextLoan == b.nextLoan
              tab := noteC tab a01 (!same) (clsOf pg "own") w (exs "lentProofAssign")
              tab := noteC tab "WA02 (report) write: the branch taken (hint / strong update / the check)" true
                s!"{ownStr p.own} | lentProofAssign | {shape}" w (exs "")
            | some ((none, hint, Tp0, strong, storable, Td0), stH) =>
              let kid := ks.toList.findSome? fun k => match byId.get? k with
                | some (c, some (some (wv, wT), sV)) =>
                  if c.t == u && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth then some (c, wv, wT, sV)
                  else none
                | _ => none
              match kid with
              | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "no record of the value's run")
              | some (c, wv, wT, sV) =>
                let entryOk := kernEq stH c.st && c.hg.1 == hint
                let pfxQuiet := kernEq stH stC
                match runT' (pushTemp wv wT "assignPlace") sV with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the push fails")
                | some (_, stP0) =>
                match runT' (asgCheckE n typed strong storable ap wT Tp0 Td0) stP0 with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the check fails")
                | some (leafT, stK) =>
                match runT' (accessPath n ap) stK with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "accessPath fails")
                | some (_, stAP) =>
                match runT' (accessInside n ap true) stAP with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "accessInside fails")
                | some (_, stAI) =>
                match runT' (asgTailE n ap) stAI with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "the old content's test, the pop or the write fails")
                | some ((old, v'), stT) =>
                match runT' (openWrite n ap) stT with
                | none => tab := noteC tab a01 true (clsOf pg "own") w (exs "openWrite fails")
                | some (_, stO) =>
                  let same := entryOk && envSigE stO.env == envSigE b.env && stO.nextLoan == b.nextLoan &&
                    stO.absTy.size == b.absTy.size
                  tab := noteC tab a01 (!same) (clsOf pg "own") w
                    (exs s!"entry {kernEq stH c.st} hint {c.hg.1 == hint} Ω {envSigE stO.env == envSigE b.env} loans {stO.nextLoan == b.nextLoan} unknowns {stO.absTy.size == b.absTy.size}")
                  let ended (a c : MState) := (liveLabels a.env).filter (!(liveLabels c.env).contains ·)
                  let eP := ended stK stAP
                  let eI := ended stAP stAI
                  let eE := ended stAI stT
                  let eO := ended stT stO
                  let chkQuiet := kernEq stK stP0
                  let oW := envSigE stO.env != envSigE stT.env
                  let thruD := ap.steps.2.any (· matches .deref)
                  let idx := asgIndexE stK ap
                  tab := noteC tab "WA02 (report) write: the branch taken (hint / strong update / the check)" true
                    s!"{ownStr p.own} | hint {hint.isSome} (reference hints {u matches .ctor .. | .val _}) | strong {strong} storable {storable} | lent leaf {leafT} | {shape}" w (exs "")
                  tab := noteC tab "WA03 (report) write: what each phase changes (prefix, check: state; access path, inside, old end, open: borrows ended)" true
                    s!"{ownStr p.own} | prefix quiet {pfxQuiet} | check quiet {chkQuiet} | path {eP.length} | inside {eI.length} | old end {eE.length} | open {eO.length} wrote {oW}" w (exs "")
                  tab := noteC tab "WA04 (report) write: the old content and the value written" true
                    s!"{ownStr p.own} | {shape} | old {asgKindE old} | value {asgKindE wv} | typed value {wT.isSome}" w (exs "")
                  -- the value waits in flight (a temporary) across the check, the access and the old content's end
                  tab := noteC tab "WA05 AssignInvD's pop: the value popped is the value the run returned (it waited unchanged)" (v' != wv)
                    (clsOf pg "own") w (exs s!"returned {clip wv.pp 60}, popped {clip v'.pp 60}")
                  let hap := !(eP ++ eI ++ eE ++ eO).isEmpty || (old matches .borrow ..) || idx || thruD || leafT || oW || strong
                  tab := noteC tab "WA06 (report) write: where something happens (ends a borrow / overwrites a borrow / an index field / through * / a lent leaf / the open writes / a strong update)" hap
                    s!"{ownStr p.own} | ends {!(eP ++ eI ++ eE).isEmpty} | overwrites a borrow {old matches .borrow ..} | index {idx} | through * {thruD} | lent leaf {leafT} | open wrote {oW} | strong {strong}"
                    w (exs s!"ended path {eP} inside {eI} old {eE} open {eO}")
                  -- the bundle's checker-side rows (lead84, task 1 (b)), each with the coverage of the runs where something
                  -- happens (WC01)
                  let cov (f : String) (t : Std.HashMap String CStat) := noteC t "WC01 (report) the bundle's rows at a write: something happens" true
                    s!"{f} | ends {!(eP ++ eI ++ eE).isEmpty} | overwrites a borrow {old matches .borrow ..} | index {idx} | through * {thruD} | open wrote {oW} | strong {strong}" w (exs "")
                  tab := cov "WA01 AssignInvD" tab
                  -- WA07 (RESTATED, lead84, whole check a: the kernel changed at 8 of 1,646 runs, the check at 7, the prefix at 1): the
                  -- stretches are QUIET (the kernel kept but the counters and the unknowns' types, which grow)
                  let pfxQ := quietE stC stH
                  let chkQ := quietE stP0 stK
                  tab := noteC tab "WA07 AssignInvD's quiet stretches: the prefix and the check are Quiet (the kernel but the counters and the new unknowns)" (!(pfxQ && chkQ))
                    (clsOf pg "own") w (exs s!"prefix {pfxQ} {kernDiffE stC stH} check {chkQ} {kernDiffE stP0 stK}")
                  tab := noteC tab "WA07b (report) the prefix or the check changes the kernel: which fields" (!(pfxQuiet && chkQuiet))
                    s!"{ownStr p.own} | prefix {kernDiffE stC stH} | check {kernDiffE stP0 stK} | lent leaf {leafT}" w (exs "")
                  -- WA09 (AssignInvD, lead84): the check keeps the invariant (KeepsInv across the quiet stretch where it makes unknowns)
                  if inv then
                    let i0 := invViolsE stP0
                    let i1 := invViolsE stK
                    tab := noteC tab "WA09 AssignInvD's check keeps the invariant" (i0.isEmpty && !i1.isEmpty)
                      (clsOf pg "own") w (exs s!"{i1}")
                  -- HT01 (AssignHintG's checker side): where the checker hands no hint and the reference does (an untyped
                  -- run at a constructor or an embedded value), the term's run reads no hint (`Term.tailHintFree`'s cases
                  -- at a constructor and an embedded value; a sealed program counted as reading it)
                  -- RESTATED (RULING-84-3): HT01 gates the narrowed clause (an untyped write whose right-hand side reads no hint, where
                  -- the checker hands none); HT02 counts the stated class (`AssignHintUC`: an untyped write whose right-hand side the
                  -- reference reads at the hint, `Term.tailHintFree` false, whatever the checker hands)
                  -- HT01, HT02 RESTATED (lead85, D427: `AssignHintUC` DELETED, `AssignHintG`'s untyped clause asked everywhere
                  -- but at the open case): HT01 gates the clause's checker side (an untyped write's right-hand side handed no
                  -- hint where the reference hands the place's type is open: HO05 at the write, counted here); HT02 reports
                  -- the open case at a write (the induction hypothesis's open case at the place's content type)
                  if !typed && (u matches .ctor .. | .val _) && hint.isNone then
                    let HT? := (runT' (placeType? n ap) stC).bind (·.1)
                    tab := noteC tab "HT01 AssignHintG's untyped clause (restated, D427): an untyped write's right-hand side handed no hint where the reference hands the place's type is at an open form"
                      (HT?.isSome && !hoOpen stC u) (clsOf pg "own") w (exs s!"{clip (u.pp []) 80}")
                    tab := cov "HT01 AssignHintG" tab
                    tab := noteC tab "HT02 (report) the open case at a write (D427): the right-hand side runs at the reference's own hint" true
                      s!"{if hoOpen stC u then "open" else "closed"} | place type {HT?.isSome} | {former u}" w (exs s!"{clip (u.pp []) 80}")
                  -- HO00 to HO02 (lead85, job 1 (a)): the reference hands the place's content type (the typed prefix's
                  -- `placeType?`, re-run at the core's entry), the checker none
                  if !typed && hint.isNone && (u matches .ctor .. | .val _) then
                    let H? := (runT' (placeType? n ap) stC).bind (·.1)
                    tab := noteC tab "HO03 (report) an unchecked write's right-hand side handed no hint: the place's type not computable at the core's entry"
                      H?.isNone (clsOf pg "own") w (exs "")
                    tab := hoTest tab (clsOf pg "own") w (exs "") "the write's right-hand side" stC u wT H?
                  -- MW01, MW02 (AssignMemG's checker leans, typed): a borrow is written only at a root; a storable strong
                  -- update writes a value typed by its content (a constructor of a declaration, or what may stand anywhere)
                  if typed then
                    tab := noteC tab "MW01 AssignMemG's lean: a typed write of a borrow is at a root" ((wv matches .borrow ..) && !ap.steps.2.isEmpty)
                      (clsOf pg "own") w (exs s!"{clip wv.pp 60}")
                    if strong && storable then
                      tab := noteC tab "MW02 AssignMemG's lean: a storable strong update writes a value typed by its content" (!selfDescE wv)
                        (clsOf pg "own") w (exs s!"{clip wv.pp 60}")
                      -- WA08 (report): the value against the old content: the same declaration and parameters (the
                      -- reference's pre-write test reads the field at the OLD content's own record), or not
                      let sameInst := match old.unmark, wv with
                        | .ind t₁ _ _ ps₁ _, .ind t₂ _ _ ps₂ _ => if t₁ == t₂ && ps₁ == ps₂ then "same declaration and parameters"
                            else if t₁ == t₂ then "same declaration, other parameters" else "another declaration"
                        | o, x => s!"old {asgKindE o}, value {asgKindE x}"
                      tab := noteC tab "WA08 (report) a storable strong update: the value against the old content" true
                        s!"{ownStr p.own} | {sameInst}" w (exs s!"old {clip old.pp 50} value {clip wv.pp 50}")
                    tab := cov "MW01 AssignMemG" tab
                  -- AW01 (AssignWriteG's checker side): the place holds the value popped after the write; after the owned
                  -- access no live label is reached at the place (where the old content is no borrow), none was ended by
                  -- it (where it is a borrow: at a root, the old borrow's end is the one end), and the old borrow is gone
                  if let some (pos, _) := runT' (varPos ap.steps.1) stK then
                    let wrote := ((runT' (content? ap) stT).bind (·.1)) == some wv
                    let fixOk := match old with
                      | .borrow l _ => (eP ++ eI).isEmpty && ap.steps.2.isEmpty && !(liveLabels stT.env).contains l
                      | _ => (reachedE stAI.env pos ap.steps.2 false).isEmpty
                    tab := noteC tab "AW01 AssignWriteG (checker side): the owned access leaves no live label reached (no borrow old content) or ends none (a borrow at a root, then ended); the place holds the value popped"
                      (!(wrote && fixOk)) (clsOf pg "own") w (exs s!"wrote {wrote} fix {fixOk} old {clip old.pp 60}")
                    tab := cov "AW01 AssignWriteG" tab
                  -- LK01 at writes (AssignLentOkG's lean) runs in the I02 block above, from the rebuilt state
    -- I03 (OpenWriteFoldG at the places a match's arms borrow or write, at its entry: where [Entry]'s capture by `&`
    -- invalidates, and every reachable state the fact is claimed of)
    if pg && p.own.isSome && (p.t matches .matchNat .. || p.t matches .matchInd ..) then
      for q in (writePlacesE 40 p.t).eraseDups do
        if !q.fieldPrefixes.isEmpty then
          if let some (o1, o2, o3, k) := openLeansE 999 q p.st then
            tab := noteC tab "BO01 OpenStepG's lean: no live label on the path of an invalidated place" (!o1) (clsOf pg "own") w (exs s!"at a match's entry, {k} places")
            tab := noteC tab "BO02 OpenStepG's lean: an invalidated proof field holds no loan and no mark" (!o2) (clsOf pg "own") w (exs s!"at a match's entry, {k} places")
            tab := noteC tab "BO03 OpenStepG (checker side): openWrite moves out the existing invalidated places, ending exactly the borrows reached inside its leaves" (!o3) (clsOf pg "own") w (exs s!"at a match's entry, {k} places")
            tab := noteC tab "BO04 (report) an invalidated place reached through * of a declaration with several constructors" (k ≥ 1000) s!"{ownStr p.own} | at a match's entry" w (exs "")
            if let some (okc, kc) := coverE 999 q p.st then
              tab := noteC tab "LK01 LentOkG's lean (D112's coverage, checker side): a dependent sibling not invalidated holds a value typed by its content" (!okc) (clsOf pg "own") w (exs s!"{kc} siblings")
              tab := noteC tab "LK01b (report) a dependent sibling not invalidated exists" (kc > 0) s!"{ownStr p.own}" w (exs "")
          if let some (ok, kk, wrote) := owAgreeE 999 q p.st then
            tab := noteC tab "I03 OpenWriteFoldG (at a match's entry, its arms' written places): openWrite is the loop over the invalidation decision's answer" (!ok)
              (clsOf pg "own") w (exs s!"place {q.steps.2.length} steps, places {kk}, wrote {wrote}")
            tab := noteC tab "I03b (report) at a match's entry: the decision's answer non-empty / openWrite wrote" (kk > 0 || wrote)
              s!"{ownStr p.own} | places {kk} | wrote {wrote}" w (exs "")
    if inv && !pEB && (p.t matches .nat || p.t matches .unit) then
      let vs := invViolsE (withFlight p.st (some (.tNat, none))) ++ invViolsE (withFlight p.st (some (.tUnit, none)))
      tab := noteC tab "F01 InvPushType: Inv after pushing Nat or Unit at a state meeting Inv" (!vs.isEmpty)
        (clsOf pg "own") w (exs s!"{vs}")
    if let some (some (v, T?), b) := pex? then
      -- R3 (lead80, docs/31 D412): the general statement's ninth change, `v.KindOf T?` in `EvalAt`'s conclusion, at EVERY
      -- recorded run's exit (typed, untyped, wanted or not); `EvalKindW` is deleted
      if !(inv && pEB) then
        let bad := match v, T? with | .borrow .., some T => !(T matches .tRef _) | _, _ => false
        tab := noteC tab "F02 EvalAt's kind (R3): a run returns a borrow at a type that is no borrow type" bad
          (clsOf pg "own") w (exs s!"{clip v.pp 80} : {T?.map (clip ·.pp 80)}")
      -- Q07 (EvalExitFlagsG, lead81): a run of `eval` ends with the one-shot flags clear
      if p.own.isSome && !(inv && pEB) then
        tab := noteC tab "Q07 EvalExitFlagsG: a run of eval ends with tailNext false and no reading handed down"
          (b.tailNext || b.tailDecl.isSome) (clsOf pg "own") w (exs s!"tailNext {b.tailNext}, tailDecl {b.tailDecl.isSome}")
      if (p.t matches .call ..) && p.own == some false && p.st.wantTy && p.st.deferCallTy && T?.isNone && !(inv && pEB) then
        let ok := match b.callTyLater with | some (.tPi _ (.pi ..) _, _) => true | _ => false
        tab := noteC tab "F03 LaterPiG: an untyped deferred call returning no type records a Π written as one" (!ok)
          (clsOf pg "own") w (exs s!"callTyLater {b.callTyLater.map fun (P, _) => clip P.pp 100}")
      -- (e5), lead81: DeclOfIndDeclaredG (the procedure alone: at a scope naming only declared inductives, an `.ind m`
      -- reading names a declared one), at every evaluation's start scope; F12s its scope premise, ScopeDeclared at the
      -- start's own readings (a candidate clause of the invariant)
      if p.own.isSome && !(inv && pEB) then
        let und := scopeUndeclE p.st
        tab := noteC tab "F12s (e5) ScopeDeclared: a reading of the top frame names an inductive the state does not declare"
          (!und.isEmpty) (clsOf pg "own") w (exs s!"{und.take 2 |>.map declStr}")
        if und.isEmpty && !(p.t matches .val _) then
          let dD : Option DeclInfo := (runT' (withLive true (declOf 1000 false [] [] p.t)) (scopeStateE p.st (topReadingsE p.st))).map (·.1)
          match dD with
          | some (DeclInfo.ind m _) =>
            tab := noteC tab "F12d (e5) DeclOfIndDeclaredG: the procedure's .ind reading at a declared scope names an undeclared inductive"
              (!p.st.inds.any (·.name == m)) (clsOf pg "own") w (exs s!"reading .ind {m}")
          | _ => pure ()
      -- UncheckedRootReadG (the deep fit's (R)): an unchecked run at no hint reads the table's inductive as one the end
      -- state declares, and a token only where the table's reading is neither `.any` nor `.conflict`
      if p.own == some false && p.hg.1.isNone && !(inv && pEB) then
        let d := declOfAt p.st p.t
        let bad1 := match d with
          | some (.ind m _) => gamma.contains m && !b.inds.any (·.name == m)
          | _ => false
        let bad2 := v matches .proof && (d == some .any || d == some .conflict || d.isNone)
        tab := noteC tab "F12 UncheckedRootReadG: an unchecked run's reading names a declared inductive, a token's reading is no any/conflict"
          (bad1 || bad2) (clsOf pg "own") w (exs s!"reading {d.map declStr}, value {clip v.pp 60}")
        -- (e5), lead81: the reading at the start's own SCOPE (`scopeState st (topReadings st)`, the table's alignment at
        -- the start): F12p reports where it fails (the pre-pass inversion `rootReadInd_of` takes as a hypothesis)
        let dS := (runT' (withLive true (declOf 1000 false [] [] p.t)) (scopeStateE p.st (topReadingsE p.st))).map (·.1)
        tab := noteC tab "F12p (report) (e5): an unchecked run's reading at its start scope fails" dS.isNone
          (clsOf pg "own") w (exs s!"start-scope reading {dS.map declStr}, state reading {d.map declStr}")
      -- Q13 (lead82, step 4: `DeclOfScopeG`, the fact the `let`'s derivation rests on): at the run's start scope `sc`,
      -- split as `p ++ s` (the first one and two readings as the parameters), the procedure's reading of the term with
      -- the scope parameter `p` at the state whose top frame is `s` is its reading with no parameter at `sc` (both
      -- failing, or both succeeding with the same answer)
      if p.own.isSome && !(inv && pEB) && !(p.t matches .val _) then
        let sc := topReadingsE p.st
        for k in [1, 2] do
          if k ≤ sc.length then
            let pP := sc.take k
            let sS := sc.drop k
            let d1 := (runT' (withLive true (declOf 1000 false pP (pP.map fun _ => "_") p.t)) (scopeStateE p.st sS)).map (·.1)
            let d2 := (runT' (withLive true (declOf 1000 false [] [] p.t)) (scopeStateE p.st sc)).map (·.1)
            tab := noteC tab "Q13 DeclOfScopeG: reading with a parameter scope is reading at the extended scope"
              (d1 != d2) (clsOf pg "own") w (exs s!"params {k}: {d1.map declStr} against {d2.map declStr}")
      -- Q12 (lead82, step 4: `ReadsAt`, the entry condition of `EvalAt` where a reading is handed down; and
      -- `ArmPrefixInvG`'s new conclusion at an arm's body): where the run is handed a reading (`tailDecl = some d` at its
      -- entry, by an enclosing `let`, `;` or an arm's lets), the procedure's reading of the term at the start's scope
      -- SUCCEEDS, with the reading handed down
      if let some dH := p.st.tailDecl then
        if p.own.isSome && !(inv && pEB) then
          let dS := (runT' (withLive true (declOf 1000 false [] [] p.t)) (scopeStateE p.st (topReadingsE p.st))).map (·.1)
          tab := noteC tab "Q12 ReadsAt: a reading handed down is the procedure's successful reading at the run's start scope"
            (dS != some dH) (clsOf pg "own") w (exs s!"handed {declStr dH}, start-scope reading {dS.map declStr}")
      if p.own.isSome then
        let (ch, _, un) := oldEntries p.st (withFlight b (some (v, T?)))
        tab := noteC tab "F10 KeepsTyped (eval)'s shadow: a new unknown an old entry names, unreferenced at the end" (!un.isEmpty)
          (clsOf pg "own") w (exs s!"changed {ch.take 4}, unreferenced {un.take 4}")
        tab := noteC tab "F10b (report) KeepsTyped (eval): old entries changed" (!ch.isEmpty)
          (clsOf pg "own") w (exs s!"changed {ch.take 4}")
    -- lead92 (job 1, item 4): EI01 `EvalInvDCall` (CHECKER: `eval` around `evalCore` at a call), re-run: from the core's
    -- entry (`coreEntryE`, the deferral and wanted flags as the fact concludes them), `evalCore` gives the recorded result
    -- and ends at the recorded exit's kernel and mode. Classed by whether the erasure pre-pass erases the call (its reading
    -- a sort, not a block: `preFlags`' `e`) and by the reading's kind. The fact asks it at every call whose reading is not a
    -- proof.
    if let (.call .., some (some (v, T?), b)) := (p.t, pex?) then
      if modeR p.st && p.own.isSome then
        let d := declOfAt p.st p.t
        let isPf := d.map (·.isProof) == some true
        let tdOk := p.st.tailDecl.isNone || p.st.tailDecl == d
        if !isPf && tdOk then
          let typedC := p.own == some true
          let e := match d with
            | some dd => match runT' (preFlags p.t dd) p.st with
                | some (some (e0, _), _) => some e0
                | _ => none
            | none => none
          let dk := match d with | some .any => "any" | some (.sort _) => "sort" | some _ => "other" | none => "none"
          let stC := { coreEntryE p.st typedC p.t with deferHere := p.st.deferCallTy }
          let bad := match runT' (evalCore 1000 typedC p.t p.hg.1 p.hg.2) stC with
            | some ((v', T'), st₁) => if (v', T') != (v, T?) then "another result"
                else if !kernEq st₁ b then "another kernel at the exit" else if st₁.erasedDepth != b.erasedDepth then "another mode" else ""
            | none => "evalCore fails on re-run"
          -- lead93 (RULING-93-2 A): the fact is RESTATED with the premise that the pre-pass does not erase the call (the
          -- table's flags `(false, false)`: `preFlags` gives `some (false, false)`, or `none` at a reading `.any`); the
          -- erased class (`e = some true`, a call read as a sort) is `ErasedCallG`'s, a REPORT row EI01e: as first stated the
          -- fact was FALSE there at 14 covered runs (Functions.RunG, …: "another kernel at the exit")
          let key := if e == some true then
              s!"EI01e (report) EvalInvDCall as first stated, at a call the pre-pass erases (ErasedCallG's path) | reading {dk} | {ownStr p.own}"
            else s!"EI01 EvalInvDCall (checker, restated: the pre-pass does not erase): evalCore from the core's entry gives the run's result, exit kernel and mode | pre-pass erases {e} | reading {dk} | {ownStr p.own}"
          tab := noteC tab key (bad != "") (clsOf pg "own") w (exs s!"{bad}")
    -- batch 5: EvalKindT (a typed run returns a type), InvPushProofG (Inv with ⋆ in flight at a run returning ⋆),
    -- ProofBindValG (a binding read as a proof holds ⋆), SuccFlightG (S's value is S of its argument's)
    if let some (some (v, T?), b) := pex? then
      if p.own == some true && !(inv && pEB) then
        tab := noteC tab "F13 EvalTypedTyG (EvalKindT's type half, R3): a typed run returns a type" T?.isNone (clsOf pg "own") w (exs s!"{clip v.pp 80}")
      if inv && v matches .proof then
        tab := noteC tab "F14 InvPushProofG (at the runs returning ⋆): Inv with ⋆ in flight" (pXB && (invViolsE b).isEmpty)
          (clsOf pg "own") w (exs "")
      if let .succ u := p.t then
        if p.own.isSome then
          let argEx := ks.toList.filterMap fun k => match byId.get? k with
            | some (c, some (some (v0, _), _)) => if c.t == u && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth then some v0 else none
            | _ => none
          if let some v0 := argEx.getLast? then
            tab := noteC tab "G01 SuccFlightG (checker side): S(u)'s value is S of its argument's" (v != .succ v0)
              (clsOf pg "own") w (exs s!"{clip v0.pp 60} ↦ {clip v.pp 60}")
            -- lead121 (G01l, GATING): the restated `SuccFlightG`'s added premise `Machine.LF v₀`, a checker Boolean
            tab := noteC tab "G01l SuccFlightG's premise LF: the argument's value holds no loan and no mark (hasLoanOrMark false)"
              v0.hasLoanOrMark (clsOf pg "own") w (exs s!"{clip v0.pp 80}")
          -- lead92 (job 1, item 3): SS01 `SuccStrictG`'s checker half at a TYPED `S(u)`: the argument's type, which
          -- `expectTy _ Nat` passed, is `Nat` itself (so the model half is that `Nat` means `nat`, not that the checker's
          -- conversion is sound at another form), and its value is not `⊥` and of a kind that can mean a number (a
          -- numeral, `S` of a value, an unknown, a sealed program)
          if p.own == some true then
            let argT := ks.toList.filterMap fun k => match byId.get? k with
              | some (c, some (some (v0, T0), _)) => if c.t == u && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth then some (v0, T0) else none
              | _ => none
            if let some (v0, T0) := argT.getLast? then
              let numKind := match v0 with | .zero | .succ _ | .abs _ | .sealed _ => true | _ => false
              tab := noteC tab "SS01 SuccStrictG (checker half): a typed S's argument is typed Nat itself, its value not ⊥ and of a numeric kind"
                (!(T0 == some .tNat && numKind)) (clsOf pg "own") w (exs s!"{clip v0.pp 60} : {T0.map (clip ·.pp 60)}")
          -- HO00 to HO02 (lead85, job 1 (a)): an unchecked `S`'s argument handed no hint at an argument form, where the
          -- reference hands `Nat` (`Term.succHint`)
          if p.own == some false && (u matches .ctor .. | .val _ | .prim "rewrite" _ | .prim "rewriteR" _) then
            let argC := ks.toList.filterMap fun k => match byId.get? k with
              | some (c, some (some (_, T0), _)) => if c.t == u && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth && c.hg.1.isNone then some (c, T0) else none
              | _ => none
            if let some (c, T0) := argC.getLast? then
              tab := hoTest tab (clsOf pg "own") w (exs "") "S's argument" c.st u T0 (some .tNat)
      -- HO00 to HO04 (lead85, RULING-85-2): an unchecked call's argument handed no hint at an argument form, where the
      -- reference hands the parameter's type: mirrored by the TYPED checker's `argHint` (the head's value and type, the
      -- earlier arguments' values), re-run at the argument's entry. The head and the arguments are the call's sub-runs at
      -- its depth, in order (an argument of a statement call runs on its own copy, one private level down)
      if let .call f as _ := p.t then
        if p.own == some false then
          let kidsC := ks.toList.filterMap fun k => match byId.get? k with
            | some (c, ex) => if c.st.depth == p.st.depth && (c.st.privateDepth == p.st.privateDepth ||
                c.st.privateDepth == p.st.privateDepth + 1) then some (c, ex) else none
            | none => none
          match kidsC.find? (fun (c, _) => c.t == f && c.st.privateDepth == p.st.privateDepth) with
          | some (hc, some (some (fv, fT), _)) =>
            let mut j := 0
            let mut ws0 : Array Value := #[]
            for (c, ex) in kidsC do
              if c.id == hc.id then continue
              if h : j < as.length then
                if c.t == as[j] then
                  if c.hg.1.isNone && (c.t matches .ctor .. | .val _ | .prim "rewrite" _ | .prim "rewriteR" _) then
                    if let some (some (_, T0), _) := ex then
                      let H? := (runT' (argHint 1000 fv fT ws0) c.st).bind (·.1)
                      tab := noteC tab "HO04 (report) an unchecked call's argument handed no hint: the parameter's type not computable (argHint, typed, re-run)"
                        H?.isNone (clsOf pg "own") w (exs s!"argument {j}")
                      tab := hoTest tab (clsOf pg "own") w (exs s!"argument {j}") "a call's argument" c.st c.t T0 H?
                  if let some (some (wv, _), _) := ex then ws0 := ws0.push wv
                  j := j + 1
          | _ => pure ()
      let _ := b
    if inv && !pEB && modeR p.st then
      let badB := (bindings p.st.env).filter fun (_, _, bd) => bd.decl.isProof && !(bd.val matches .proof)
      tab := noteC tab "F15 (report) ProofBindValG as it was stated (FALSE, D401): every binding read as a proof holds ⋆, at a state meeting Inv" (!badB.isEmpty)
        (clsOf pg "own") w (exs s!"{badB.take 1 |>.map fun (_, _, bd) => s!"{bd.hint.name} : {declStr bd.decl} = {clip bd.val.pp 60}"}")
      -- the restatement (lead79, D403): ⋆ or ⊥ at a binding read as a proof. Main's D162 (merged by lead80): a recursive
      -- lemma's own-name slot holds ⋆, so the global function at a Π reading lead79's form admitted is GONE from the row
      -- (before D162: `!(bd.val matches .gfn _ && bd.decl matches .pi _)` was a third disjunct)
      let badB2 := (bindings p.st.env).filter fun (_, _, bd) => bd.decl.isProof &&
        !(bd.val matches .proof) && !(bd.val matches .bot)
      let botB := (bindings p.st.env).filter fun (_, _, bd) => bd.decl.isProof && bd.val matches .bot
      tab := noteC tab "F15b (report) a binding read as a proof holds ⊥" (!botB.isEmpty) (clsOf pg "own") w
        (exs s!"{botB.take 1 |>.map fun (_, _, bd) => s!"{bd.hint.name} : {declStr bd.decl}"}")
      tab := noteC tab "F15r (P⋆) ShapeFacts.proofBinds (lead80; was ProofBindShapeG): a binding read as a proof holds ⋆ or ⊥"
        (!badB2.isEmpty) (clsOf pg "own") w (exs s!"{badB2.take 1 |>.map fun (_, _, bd) => s!"{bd.hint.name} : {declStr bd.decl} = {clip bd.val.pp 60}"}")
    -- lead80 (e4): `GlobalsOk.written`, every global's type as its definition's check gave it, as written
    if inv && !pEB && modeR p.st then
      let badG := p.st.globals.filter fun g =>
        (match g.fn? with
          | some (.fix _ hs ds c _ _) => g.ty != .tPi [] (.pi hs ds c) []
          | _ => false) ||
        ((g.val matches .gfn _ | .clo ..) && !(g.ty matches .tPi _ (.pi ..) _))
      tab := noteC tab "W01 (e4) GlobalsOk.written: a function definition's type is its own Π as written; a global holding a function value has a type written as a Π"
        (!badG.isEmpty) (clsOf pg "own") w (exs s!"{badG.take 1 |>.map (·.name)}")
    -- does the step meet it: a plain-mode read of a variable whose binding is read as a proof but holds no ⋆
    if let (.place (.var x), some (some (v, _), _)) := (p.t, pex?) then
      if modeR p.st then
        let bd? := match p.st.env[p.st.env.size - 1]? with
          | some fr => if x < fr.binds.size then fr.binds[fr.binds.size - 1 - x]? else none
          | none => none
        if let some bd := bd? then
          if bd.decl.isProof then
            tab := noteC tab s!"F15c a plain read of a variable read as a proof returns ⋆ (ProofReadSelfFreeG DELETED, lead80: from (P⋆) and E1's ≠ ⊥) | {declStr bd.decl}" (!(v matches .proof))
              (clsOf pg "own") w (exs s!"{bd.hint.name} = {clip v.pp 60}")
    -- batch 6: ErasedVarInvG (E1: an erased read of a variable returns its binding's value, keeps the state), ReadInvD
    -- (a read's value is the place's content after its access, and is not ⊥), KernelEmbOkG's shadow ((EV) at the entry)
    if let (.place q, some (some (v, T?), b)) := (p.t, pex?) then
      if modeR p.st && p.own.isSome && !(inv && pEB) then
        if let .var x := q then
          if (flagsAt p.st p.t).map (·.2) == some true then
            let bd? := match p.st.env[p.st.env.size - 1]? with
              | some fr => if x < fr.binds.size then fr.binds[fr.binds.size - 1 - x]? else none
              | none => none
            let ok := match bd? with
              | some bd => v == bd.val && bd.decl.isProof && !(bd.val matches .bot) && (keptE p.st b).isEmpty && p.st.goal == b.goal &&
                (((T?.isNone || T? == bd.ty) && kernEq p.st b) || (bd.ty.isNone && bd.lazyTy.isSome && T?.isSome))
              | none => false
            tab := noteC tab "F16 ErasedVarInvG (E1): an erased read of a variable returns its binding's value (not ⊥, lead80), Kept, the goal, the kernel or a deferred type"
              (!ok) (clsOf pg "own") w (exs s!"{clip v.pp 60}, kept {keptE p.st b}")
            -- lead92 (job 1, item 2): PB01 `ProofBindG`'s checker half at a CHECKED read of a variable holding `⋆` (no
            -- boundary: every frame checked): the binding is no [Rec] entry's, and its type is a proposition (its stored
            -- type `isPropV`) or deferred (a parameter of a body run in place, read at arguments)
            if p.own == some true then
              if let some bd := bd? then
                if bd.val matches .proof then
                  let tyOk := match bd.ty with
                    | some T => (runT' (isPropV 1000 T) p.st).map (·.1) == some true
                    | none => bd.lazyTy.isSome
                  tab := noteC tab "PB01 ProofBindG (checker half): a checked frame's binding holding ⋆ is no [Rec] entry's, its type a proposition or deferred"
                    (!(bd.recUid.isNone && tyOk)) (clsOf pg "own") w (exs s!"{bd.hint.name} : {bd.ty.map (clip ·.pp 60)}, rec {bd.recUid}")
        if !b.lastErased && !(v matches .proof) then
          match runT' (do accessPath 1000 q; accessInside 1000 q) p.st with
          | some (_, stA) =>
            let c := ((runT' (content? q) stA).bind (·.1) : Option Value)
            -- (not the typing flag: a recorded exit's `typing` is overridden to the run's own flag, `located`'s `ownTyping`)
            let bad := c != some v || (v matches .bot) || !((keptE stA b).isEmpty)
            tab := noteC tab "F18 ReadInvD (checker side): a read returns the place's content after its access, no ⊥, Kept from the access"
              bad (clsOf pg "own") w (exs s!"content {c.map (clip ·.pp 60)}, value {clip v.pp 60}, kept {keptE stA b}")
          | none => pure ()
        -- lead92 (job 1, item 2): the direct read's two mixed facts, their checker halves, at an unerased read the table
        -- reads as data (no projection: `projIn` finds none), re-run from the entry. PT01 `PlaceTypeG`: the type part
        -- (`placeTyPart` at the entry's wanted flag) gives a type in a typed run, keeps Kept, the typing flag and the goal,
        -- keeps Inv, names only unknowns below its counter, and the value the read returns has its kind (a borrow at a
        -- borrow type). RO01 `ReadOutG`: the value read holds no `⊥` in its DATA (the reference's read tests the value
        -- whole: a constructor's fields, a borrow's or a mark's content; a `⊥` inside a type or a sealed program is no
        -- data, D68), at a copy as at a move.
        let noProj := (runT' (projIn 1000 q) p.st).map (·.1.isNone) == some true
        if noProj && !b.lastErased && flagsAt p.st p.t == some (false, false) then
          let typedR := p.own == some true
          -- lead121 (PT01t, GATING): the restated `PlaceTypeG` guards only its type-AGREEMENT clause (`PlaceOwed`); its
          -- checker half has no premise excluding a read returning the bare token (lead115's class), which PT01 skipped:
          -- the same test there under its own key; RS01, RO01 keep their selection (not the token)
          let tokR := v matches .proof
          let ptK := if tokR then "PT01t PlaceTypeG (checker half) at a read returning the bare token (the class PT01 skipped): the same test"
            else "PT01 PlaceTypeG (checker half): the type part keeps Kept, typing, goal, Inv; typed it gives a type; unknowns below; the value's kind"
          -- from the core's entry (`coreEntryE`: eval's prelude, the wanted flag `typed || wantTy`)
          let stC := coreEntryE p.st typedR p.t
          let tyPart : M (Option Value) := do
            let T ← if typedR then some <$> placeType 1000 q else if stC.wantHere then placeType? 1000 q else pure none
            if typedR then if let some T := T then repackAt 1000 q T "read whole"
            pure T
          match runT' tyPart stC with
          | some (T?', st₁) =>
            let kindOk := match v, T?' with | .borrow .., some T => (T matches .tRef _) | _, _ => true
            let below := match T?' with
              | some T => !(T.anyAtom fun a => match a with | .abs σ => σ ≥ st₁.absTy.size | _ => false)
              | none => true
            let vs := (if typedR && T?'.isNone then ["no type in a typed run"] else []) ++ keptE stC st₁ ++
              (if st₁.goal != stC.goal then ["goal"] else []) ++ (if st₁.typing != stC.typing then ["typing"] else []) ++
              (if inv then invViolsE st₁ else []) ++ (if below then [] else ["an unknown above the counter"]) ++
              (if kindOk then [] else ["a borrow read at a type that is no borrow type"])
            tab := noteC tab ptK
              (!vs.isEmpty) (clsOf pg "own") w (exs s!"{vs}: {T?'.map (clip ·.pp 60)}")
            -- RS01 (lead94, RULING-94-1 (2), gating) `RepackC`: a TYPED type part gives a type at which [Repack]
            -- "read whole", re-run at the state the type part leaves, passes
            if typedR && !tokR then
              let rs := match T?' with
                | some T => (runT' (repackAt 1000 q T "read whole") st₁).isSome
                | none => false
              tab := noteC tab "RS01 RepackC (checker half of RepackSoundG): a typed type part gives a type at which [Repack] read whole, re-run after it, passes"
                (!rs) (clsOf pg "own") w (exs s!"{T?'.map (clip ·.pp 60)}")
          | none =>
            tab := noteC tab ptK
              true (clsOf pg "own") w (exs s!"the type part fails on re-run: {match runMachine tyPart stC 200000 with
                | (.fail (.error m _), _, _) => clip m 160 | (.fail (.stuck _), _, _) => "stuck" | (.exhausted m, _, _) => s!"exhausted {m}" | _ => "?"}")
          -- RO02 (lead142, gating): `ReadOutC`'s conjuncts added by lead141 (OPEN.md row 206): the value read holds no
          -- loan and no mark (sealed programs, closures and captures included) and no borrow below its root
          tab := noteC tab "RO02 ReadOutC (checker half): the value read holds no loan, no mark and no borrow below its root"
            (v.hasLoanOrMark || v.borrowBelowRoot) (clsOf pg "own") w (exs s!"{clip v.pp 80}")
          if !tokR then
            tab := noteC tab "RO01 ReadOutG (checker half): the value read holds no ⊥ in its data (the reference reads only whole values)"
              (dataHole 12 v) (clsOf pg "own") w (exs s!"{clip v.pp 80}")
            -- RO01b (report, the attack's target): a value read holding `⊥` outside its data (inside a type or a sealed
            -- program: D68's copy read of a proposition whose stuck equation mentions a moved place), by mode
            tab := noteC tab s!"RO01b (report) a value read holding ⊥ outside its data (D68) | {ownStr p.own}"
              (v.hasHole && !dataHole 12 v) (clsOf pg "own") w (exs s!"{clip v.pp 120}")
    if inv && !pEB && modeR p.st && (stCleanViols p.st).isEmpty then
      let ev := embeddedVals.check (normE p.st)
      tab := noteC tab "F17 KernelEmbOkG's shadow: (EV)'s per-value tests at every value a term the state holds embeds, at a clean state meeting Inv"
        (!ev.isEmpty) (clsOf pg "own") w (exs s!"{ev.take 1 |>.map fun v => s!"{v.kind}: {v.detail}"}")
    -- lead94 (RULING-94-1 (b), report): the checker's side of the model change "a sealed program means its run's value
    -- where it is WHOLE, `err` otherwise". SB01: a sealed program held in Ω (inside any value) or embedded in a term the
    -- state holds or runs, whose TEXT embeds `⊥` in any position. SB02: a value embedded in a term the state holds or
    -- runs that holds `⊥` in a DATA position (`dataHole`: itself, a field, a borrow's or a mark's content).
    if p.own.isSome then
      let sealedBot (v : Value) : Bool := v.anyAtom fun | .sealed t => t.anyAtom (· == .bot) | _ => false
      let omegaVs := (posVals p.st.env).map (·.2)
      let embs := ((codeHolders p.st).flatMap (·.2)) ++ termCodeVals p.t
      let sb1 := (omegaVs ++ embs).filter sealedBot
      tab := noteC tab s!"SB01 (report) a sealed program in Ω or embedded in a held or running term whose text embeds ⊥ | {ownStr p.own}"
        (!sb1.isEmpty) (clsOf pg "own") w (exs s!"{sb1.head?.map (clip ·.pp 120)}")
      let sb2 := embs.filter (dataHole 12)
      tab := noteC tab s!"SB02 (report) a value embedded in a held or running term holding ⊥ in a data position | {ownStr p.own}"
        (!sb2.isEmpty) (clsOf pg "own") w (exs s!"{sb2.head?.map (clip ·.pp 120)}")
      -- lead159: FT01 (report): at every sealed program of a FILL shape the state holds (Ω, a stored type, an
      -- unknown's type, the goal) or embeds in a held or running term, the type the checker reads (`sealedType`)
      -- against the cell's own type (its ascription, else its initial content's `valType?`), as the reference's `peek`
      -- reads it; FT02 (report): the callee's domain reading (the checker's before lead159) against the same. Each
      -- distinct text once per run; the class by its cell's ascription
      let held := omegaVs ++ embs ++ ((bindings p.st.env).filterMap fun (_, _, b) => b.ty) ++ p.st.absTy.toList ++
        p.st.goal.toList
      for t in held.flatMap ftSealedsV do
        let some (_, j) := ftFill? t | continue
        let key := t.pp []
        if ftSeen.contains key then continue
        ftSeen := ftSeen.insert key
        let asc := match (ftCells t)[j]? with | some (_, some _) => "ascribed" | _ => "unascribed"
        let C? := (runT' (ftCellTy 1000 t j) p.st).map (·.1)
        let R? := (runT' (sealedTypeQ 1000 t) p.st).map (·.1)
        let D? := (runT' (ftDomTy 1000 t) p.st).map (·.1)
        let shw (X? : Option (Option Value)) : String := match X? with
          | some (some X) => clip X.pp 60 | some none => "none" | none => "fails"
        let ex := s!"{w}: {clip key 160} | read {shw R?} | domain {shw D?} | cell {shw C?}"
        let cv (X Y : Value) : Bool := (runT' (conv 1000 X Y) p.st).map (·.1) == some true
        let c1 := ftClass cv R? C?
        tab := noteC tab "FT01 (report: every fill, by class) a fill's type as the checker reads it (sealedType) against its cell's own type"
          true s!"{c1} | {asc}" w ex
        let c2 := ftClass cv D? C?
        tab := noteC tab "FT02 (report: every fill, by class) a fill's type read off the callee's domain against its cell's own type"
          true s!"{c2} | {asc}" w ex
    -- batch 8: the erased match on a proof (`ProofMatchRunG`) and the erased call of a lemma (`LemmaCallRunG`,
    -- `LemmaHeadG`), at every evaluation the table reads as a proof
    if p.own.isSome && modeR p.st && !(inv && pEB) then
      match p.t, pex? with
      | .matchInd _ ty _, some (some (v, T?), b) =>
        -- lead108: `ProofMatchRunG` RESTATED with the scrutinee's type a proposition (its declaration's sort 0); the
        -- erased matches on a DATA scrutinee it admitted before (EtaClass.EtaA, EtaAU) are K01x's (report), by class
        let propTy := (runT' (do pure ((← lookupInd ty).sort == 0)) p.st).map (·.1) == some true
        if (flagsAt p.st p.t).map (·.2) == some true &&
            (runT' (do Ochr.largeElim (← lookupInd ty)) p.st).map (·.1) == some false && !propTy then
          let cls := if blockClassAt p.st p.t p.own then "the block class"
            else if tailSevClassAt p.st p.t p.own then "the tail class" else s!"no derived step's class ({ownStr p.own})"
          tab := noteC tab "K01x (report) an erased match on a DATA scrutinee (not a proposition), outside ProofMatchRunG since lead108: by the class of the step that would cover it"
            true (clsOf pg cls) w (exs s!"{cls}; {clip v.pp 60} : {T?.map (clip ·.pp 60)} (given {p.hg.2.map (clip ·.pp 60)})")
        if (flagsAt p.st p.t).map (·.2) == some true &&
            (runT' (do Ochr.largeElim (← lookupInd ty)) p.st).map (·.1) == some false && propTy then
          let bad := !(v matches .proof) || !(keptE p.st b).isEmpty || p.st.goal != b.goal || !growsE p.st b ||
            (p.own == some false && T?.isSome) || (p.own == some true && T? != p.hg.2)
          tab := noteC tab "K01 ProofMatchRunG (checker side): an erased match on a proof (its type a proposition, lead108) returns ⋆, Kept, the goal, counters grown, its type the given one (typed) or none"
            bad (clsOf pg "own") w (exs s!"{clip v.pp 60} : {T?.map (clip ·.pp 60)} (given {p.hg.2.map (clip ·.pp 60)}), kept {keptE p.st b}")
      | .call (.const g) _ _, some (some (v, _), b) =>
        if (flagsAt p.st p.t).map (·.2) == some true then
          let bad := !(v matches .proof) || !(keptE p.st b).isEmpty || p.st.goal != b.goal || b.callTyLater.isSome
          tab := noteC tab "K02 LemmaCallRunG (checker side): an erased call of a lemma returns ⋆, Kept, the goal, no deferred call type"
            bad (clsOf pg "own") w (exs s!"{clip v.pp 60}, kept {keptE p.st b}, later {b.callTyLater.isSome}")
          tab := noteC tab "K03 LemmaHeadG (checker side): the erased call's head is a global of the state"
            (!p.st.globals.any (·.name == g)) (clsOf pg "own") w (exs g)
      | _, _ => pure ()
    -- batch 7: the leaf's goal facts (`BodyReturnsKeepsGoal`, `PopFrameKeepsGoal`), at every leaf (a tail check's own
    -- evaluation's exit), and `RewriteGoalCleanG` at every `rewrite` at a body's end
    if p.tailEntry.isSome then
      if let some (some (v, some T), stl) := pex? then
        if let some (_, s1) := runT' (bodyReturns 1000 "sweep" v T [] "") stl then
          tab := noteC tab "P01 BodyReturnsKeepsGoal: the leaf's return keeps the goal" (s1.goal != stl.goal) (clsOf pg "leaf") w (exs "")
        if stl.env.size > 1 then
          if let some (_, s2) := runT' (popFrame 1000) stl then
            tab := noteC tab "P02 PopFrameKeepsGoal: popping the leaf's frame keeps the goal" (s2.goal != stl.goal) (clsOf pg "leaf") w (exs "")
    if let (.prim nm [h, _], none) := (p.t, p.own) then
      if (nm == "rewrite" || nm == "rewriteR") && modeR p.st then
        if let some G := p.st.goal then
          let n0 := p.st.absTy.size
          if (termCodeVals h).all (valCleanE n0) && tyCleanE n0 G then
            if let some (G', s') := runT' (rewriteGoal 1000 (nm == "rewriteR") h G) p.st then
              tab := noteC tab "R01 RewriteGoalCleanG: a rewrite of a clean goal by a clean proof term gives a clean goal"
                (!tyCleanE s'.absTy.size G') (clsOf pg "own") w (exs s!"{clip G'.pp 80}")
    -- batch 3: OccursLiveG (every label occurring in Ω is live), at the entry of a run meeting Inv
    if inv && !pEB && modeR p.st then
      let env := p.st.env
      let badL := (posVals env).filterMap fun (_, v) =>
        if v.anyAtom (fun a => match a with | .loan l => !liveLoan env l | .borrow l _ => !liveLoan env l | _ => false) then some v else none
      tab := noteC tab "O01 OccursLiveG: every label occurring in Ω is live, at a state meeting Inv" (!badL.isEmpty)
        (clsOf pg "own") w (exs s!"{badL.take 1 |>.map (clip ·.pp 80)}")
    -- batch 3: JoinContG's checker side, at each arm of a match at a body's end whose own leaf is its direct evaluation:
    -- the join's continuation run from the recorded leaf with the leaf's value (the outer continuation pushes it)
    if p.own.isNone && ((p.t matches .matchNat ..) || (p.t matches .matchInd ..)) && modeR p.st then
      for k in ks do
        let some (c, _) := byId.get? k | continue
        if !(c.own.isNone && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth) then continue
        if (c.t matches .letIn ..) || (c.t matches .seq ..) || (c.t matches .matchNat ..) || (c.t matches .matchInd ..) ||
           (c.t matches .prim ..) then continue
        for k2 in kids.getD c.id #[] do
          let some (e, eex?) := byId.get? k2 | continue
          let some (some (v, some T), stl) := eex? | continue
          if !(e.tailEntry.isSome && e.t == c.t) then continue
          let (_, eXB) := bads.getD e.id (false, false)
          if inv && eXB then continue
          let kcap : Value → Value → M Unit := fun r R => pushTemp r (some R) "sweep"
          match runT' (joinCont 1000 p.t kcap) c.st with
          | none => pure ()
          | some (kc, _) =>
            match runT' (kc v T) stl with
            | none => tab := noteC tab "J01b (report) JoinContG: the join's continuation fails from the recorded leaf" true (clsOf pg "arm") w (exs s!"{clip v.pp 80}")
            | some (_, stk) =>
              let vs := (if growsE stl stk then [] else ["counters shrink"]) ++ ((keptE stl stk).filter (· != "top readings")) ++
                (if stl.goal != stk.goal then ["goal (syntactic)"] else []) ++ (if inv then invViolsE stk else [])
              tab := noteC tab "J01 JoinContG (checker side): the join's drop from a leaf meeting Inv keeps Kept, grows the counters, keeps Inv with the result in flight"
                (!vs.isEmpty) (clsOf (pg && gateOf e eex?) "arm") w (exs s!"{vs}; v = {clip v.pp 80}")
    -- batch 2: the matches (the arms' recorded entries: the tail checks one level below, at the same depth)
    if (p.t matches .matchNat ..) || (p.t matches .matchInd ..) then
      if modeR p.st && !(inv && pEB) then
        let armSts := ks.toList.filterMap fun k => match byId.get? k with
          | some (c, cex?) => if c.own.isNone && c.st.depth == p.st.depth && c.st.privateDepth == p.st.privateDepth then some (c.t, c.st, cex?.map (·.2)) else none
          | none => none
        let mm := matchMirror inv p armSts
        for (key, bad, d) in mm do
          tab := noteC tab key bad (clsOf pg "own") w (exs d)
        -- lead80 (task 2, RULING-80-E1): M03c counts a world whose arm has no recorded run BELOW THIS tail check. Asked
        -- here: does the arm have a TYPED run (a tail check, or an evaluation with its run flag set) ANYWHERE in the same
        -- definition's check at the same call depth? And what is the run around the tail check (its ancestors)?
        if p.own.isNone then
          let armTerms : List Term := match p.t with
            | .matchNat _ z s => [z, s]
            | .matchInd _ _ as => as.map (·.2)
            | _ => []
          let typedRun (a : Term) : Option OpenE :=
            (closed.find? fun (r, _) => r.t == a && r.own != some false && r.st.depth == p.st.depth).map (·.1)
          -- is `r` recorded below `p` (its parent chain reaches `p`)?
          let under (r : OpenE) : Bool := Id.run do
            let mut cur := r.par
            for _ in [0:256] do
              match cur with
              | some q => if q == p.id then return true else cur := (byId.get? q).bind (·.1.par)
              | none => return false
            return false
          let typedRunUnder (a : Term) : Option OpenE :=
            (closed.find? fun (r, _) => r.t == a && r.own != some false && under r).map (·.1)
          let anc : String := Id.run do
            let mut out : List String := []
            let mut cur := p.par
            for _ in [0:6] do
              match cur.bind (byId.get? ·) with
              | some (q, _) =>
                out := out ++ [s!"{former q.t}({ownStr q.own}, depth {q.st.depth}, priv {q.st.privateDepth})"]
                cur := q.par
              | none => break
            return " <- ".intercalate out
          let worlds := mm.filterMap fun (key, bad, d) =>
            if bad && key.startsWith "M03c" then ((d.drop 6).takeWhile (·.isDigit)).toNat? else none
          for c in worlds do
            let some a := armTerms[c]? | continue
            let found := typedRun a
            tab := noteC tab "M03d a split world whose arm has NO typed run anywhere in the definition's check at its call depth (lead80)"
              found.isNone (clsOf pg s!"depth {p.st.depth}") w
              (exs s!"world {c}; arm {clip (a.pp []) 100}; ancestors {anc}")
            -- where the typed run is: below this tail check (with the records between), or elsewhere only (the same text)
            let cls : String := match typedRunUnder a with
              | some r =>
                let between : String := Id.run do
                  let mut out : List String := []
                  let mut cur := r.par
                  for _ in [0:8] do
                    if cur == some p.id then break
                    match cur.bind (byId.get? ·) with
                    | some (q, qex?) =>
                      out := out ++ [s!"{former q.t}({ownStr q.own}, d{q.st.depth}, p{q.st.privateDepth}, {if qex?.isSome then "exit" else "NO EXIT"})"]
                      cur := q.par
                    | none => break
                  return " <- ".intercalate out
                s!"below the tail check: {former r.t} {ownStr r.own}, the records between: {between}"
              | none => match found with
                | some r => s!"ELSEWHERE ONLY (the same text): {former r.t} {ownStr r.own} priv {r.st.privateDepth}"
                | none => "NO typed run"
            tab := noteC tab "M03e (report) where the arm of a split world M03c flags has its typed run (lead80)"
              true cls w (exs s!"world {c}; arm {clip (a.pp []) 80}; ancestors {anc}")
          if mm.any fun (k, _, d) => k.startsWith "M03b" && d.startsWith "known" then
            for a in armTerms do
              if armSts.any (·.1 == a) then continue
              tab := noteC tab "M03k (report) an arm a match on a KNOWN constructor does not take, with no typed run anywhere in the definition's check at its call depth (lead80)"
                (typedRun a).isNone (clsOf pg s!"depth {p.st.depth}") w (exs s!"arm {clip (a.pp []) 100}; ancestors {anc}")
    -- the seams
    let mut prev : Option (MState × Option (Value × Option Value) × String × Bool × Option OpenE) := some (p.st, none, "entry", !pEB, none)
    -- lead110: the call point of a call (the last argument's exit, or the head's at no argument), kept for CF01 after a
    -- stuck body: the body's failed run ends `prev`, so the call point is held here
    let mut cfPt : Option (MState × Value × Option Value) := none
    let mut cfBelowFail := false
    let mut cfAnyBelow := false
    for k in ks do
      let some (c, cex?) := byId.get? k | continue
      if !priv && c.st.privateDepth > 0 then continue
      let r := roleIn p c
      let cg := gateOf c cex?
      let (cEB, cXB) := bads.getD c.id (false, false)
      if inv then
        tab := noteC tab s!"Y01 Inv at a sub-run's entry | {former p.t} → {r}" cEB (clsOf cg r) w (exs s!"at {former c.t}")
      if c.st.privateDepth > p.st.privateDepth then continue
      -- lead110: CF01 after a stuck body ([App-close]: `catchStuck` around `runBody` closes the call off): the LAST sub-run
      -- one call below FAILED and the call SUCCEEDED (fired after the loop): `callFn` caught a stuck run and ran `closeCall`
      -- from the call point, at the call's depth (no sub-run below follows). An earlier failed sub-run below followed by a
      -- successful one is a body that went on (seen: ArrayLemmas.CountJoin's `EqB`, returning `false`): not selected
      if let .call (.const g) as _ := p.t then
        if let some (ps0, some (vA, TA), pr, _, _) := prev then
          if (pr == "an argument" || (pr == "head" && as.isEmpty)) && r != "an argument" && r != "head" then
            cfPt := some (ps0, vA, TA)
        if c.st.depth > p.st.depth then
          cfBelowFail := cex?.isNone
          cfAnyBelow := true
      if let some (ps, pfl, prole, pinv, po?) := prev then
        let g := pg && cg
        let sk := s!"{former p.t}: {prole} → {r}"
        tab := noteC tab s!"Y02 counters grow across the seam | {sk}" (!growsE ps c.st) (clsOf g r) w (exs "")
        let kd := keptE ps c.st
        tab := noteC tab s!"Y03 (report) Kept across the seam | {sk}" (!kd.isEmpty) (clsOf g s!"{r} | {kd}") w (exs s!"{kd}")
        -- a borrow-typed match's join (`MatchLend.lean`), at the arm of a match evaluated (not at a body's end):
        -- the labels reserved by the match's prefix (allocated since its entry, occurring nowhere) and marked
        if p.own.isSome && ((p.t matches .matchNat ..) || (p.t matches .matchInd ..)) && c.st.depth == p.st.depth then
          if c.own.isSome then
            let occ (st : MState) (l : Nat) : Bool := (posVals st.env).any fun (_, v) =>
              v.anyAtom fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)
            let G := (List.range c.st.nextLoan).filter fun l => l ≥ p.st.nextLoan && !occ c.st l
            tab := noteC tab s!"B00 (report) an evaluated match's sub-run starts with a label reserved since the match's entry | {r}" (!G.isEmpty) (clsOf g r) w (exs s!"{G}")
            if !G.isEmpty then
              if let some (cv?, stX) := cex? then
                let key (x : Site) := (x.pos, pathKey x.path, x.fill)
                -- lead91 (RULING-91-1): re-pointed at the restated `ReservedKeptG`, `joinDrop`'s run as the checker runs it
                -- (the arm at its own fuel, then the join's drops): from the arm's start to the drops' end. As first
                -- stated (one fuel for both) no run met the fact; the row, on the checker's own runs, could not show it.
                let stJ : MState := match cv?, runT' (staticJoin 1000 p.t) c.st with
                  | some (av, aT), some ((drops, _), _) =>
                    if drops.isEmpty then stX else
                    match runT' (do
                        let fl ← getFlags
                        pushTemp av aT "joinDrop"
                        for q in drops do dropAtJoin 1000 (← movedPlace 1000 q)
                        discard popTemp
                        setFlags fl) stX with
                    | some (_, s) => s
                    | none => stX
                  | _, _ => stX
                let badG := G.filter fun l => occ stJ l || (envSitesOf stJ.env l).length != (envSitesOf c.st.env l).length ||
                  !((envSitesOf stJ.env l).map key).all (((envSitesOf c.st.env l).map key).contains ·)
                tab := noteC tab "B01 ReservedKeptG (the arm and the join's drops): a reserved label stays reserved with the same marks"
                  (!badG.isEmpty) (clsOf g r) w (exs s!"reserved {G}, changed {badG}")
                let d0 := (runT' (staticJoin 1000 p.t) c.st).map (·.1.1)
                let d1 := (runT' (staticJoin 1000 p.t) stX).map (·.1.1)
                let k0 := d0.map (·.map placeKey)
                let k1 := d1.map (·.map placeKey)
                let sameSet := match k0, k1 with
                  | some a, some b => a.all b.contains && b.all a.contains
                  | none, none => true
                  | _, _ => false
                tab := noteC tab "B02 (report) StaticJoinStableG (FALSE, DELETED, D402): the static join's moved places the same LIST before and after the arm"
                  (d0 != d1) (clsOf g r) w (exs s!"{k0} vs {k1}")
                tab := noteC tab "B02r (report) the static join's moved places the same SET before and after the arm"
                  (!sameSet) (clsOf g r) w (exs s!"{d0.map (·.map placeKey)} vs {d1.map (·.map placeKey)}")
        -- JoinDropG (restated, D402: the ENTRY-time list) at every evaluated match's arm: the drops `staticJoin` gives
        -- at the arm's entry, run from the arm's exit with its result in flight
        if p.own.isSome && ((p.t matches .matchNat ..) || (p.t matches .matchInd ..)) && c.own.isSome &&
            c.st.depth == p.st.depth && (r.startsWith "arm" || r == "an arm") then
          if let some (some (v, T?), stX) := cex? then
            if !(inv && cXB) then
              if let some ((drops, _), _) := runT' (staticJoin 1000 p.t) c.st then
                -- lead86 (RULING-86-5): `JoinDropG` restated to the POPPED value: the checker's own lines after the arm
                -- (`Master.joinAfter`: nothing at an empty list, else the drops with the value waiting, the popped value)
                let dr : M (Value × Option Value) := do
                  if drops.isEmpty then return (v, T?)
                  let fl ← getFlags
                  pushTemp v T? "joinDrop"
                  for q in drops do dropAtJoin 1000 (← movedPlace 1000 q)
                  let v₂ ← popTemp
                  setFlags fl
                  pure (v₂, T?)
                match runT' dr stX with
                | none => tab := noteC tab "B03b (report) JoinDropG: the entry-time drops fail from the arm's exit" true (clsOf g r) w (exs s!"{drops.length} drops")
                | some ((v₂, _), st₂) =>
                  tab := noteC tab "B03d (report) JoinDropG: the popped value differs from the pushed (a drop rewrote the waiting value)"
                    (v₂ != v) (clsOf g r) w (exs s!"{drops.length} drops")
                  -- lead87 (RULING-87-6 (a)): TM03j, the clause's positions across the join's drops (arm's exit to after)
                  let tvJ := tmViols stX st₂
                  tab := noteC tab "TM03j the twelfth change's positions across the join's drops"
                    (!tvJ.isEmpty) (s!"{clsOf g r} | {tvJ.take 2}") w (exs s!"{tvJ.take 3}")
                  -- lead88 (RULING-88-1, 1): the uniform clause across the join's drops, the temporaries below and the
                  -- waiting value itself (pushed `v`, popped `v₂`)
                  let (tlpJ, tllJ, tlrJ, tlnJ, _) := tlScan stX st₂
                  if tlnJ > 0 then
                    tab := noteC tab "TL01j a label-holding temporary below the join, same frame and index"
                      (!tlpJ.isEmpty) (s!"{clsOf g r} | {tlpJ.take 2}") w (exs s!"{tlpJ.take 3}")
                    tab := noteC tab "TL02j the two-case clause below the join: the SAME label, or ⊥ only at a positive private depth; ⊥ kept ⊥"
                      (!tllJ.isEmpty) (s!"{clsOf g r} | {tllJ.take 2}") w (exs s!"{tllJ.take 3}")
                    tab := noteC tab "TL03j (report) a label-holding temporary below the join rewritten"
                      (!tlrJ.isEmpty) (clsOf g r) w (exs s!"{tlrJ.take 2}")
                  if let .borrow lv _ := v then
                    let keep := match v₂ with | .borrow l₂ _ => l₂ == lv | .bot => stX.privateDepth > 0 | _ => false
                    tab := noteC tab "TL02v the join's waiting value holding a label: the popped value holds the SAME label, or ⊥ only at a positive private depth"
                      (!keep) (clsOf g r) w (exs s!"{clip v.pp 60} ↦ {clip v₂.pp 60}")
                    tab := noteC tab "TL03v (report) the join's waiting value holding a label: rewritten"
                      (v₂ != v) (clsOf g r) w (exs s!"{clip v.pp 60} ↦ {clip v₂.pp 60}")
                  -- lead87 (job 2): the popped value's kind (`Value.KindOf`: a borrow at a borrow type), from the pushed one's
                  let vs := (if growsE stX st₂ then [] else ["counters shrink"]) ++ keptE stX st₂ ++
                    (if inv then invViolsE (withFlight st₂ (some (v₂, T?))) else []) ++
                    (if kindOkE v T? && !kindOkE v₂ T? then ["the popped value's kind"] else [])
                  tab := noteC tab "B03 JoinDropG (checker side, the entry-time drops; restated, the POPPED value): from the arm's exit meeting Inv, Kept, counters grown, Inv with the popped value in flight, its kind kept"
                    (!vs.isEmpty) (clsOf g r) w (exs s!"{vs}; {drops.length} drops")
                  tab := noteC tab "B03c (report) JoinDropG: the goal changed syntactically by the drops" (stX.goal != st₂.goal) (clsOf g r) w (exs "")
                  -- lead89 (RULING-89-1): `KeptOrEnded` at each `dropAtJoin` of the drops (after its `movedPlace`)
                  if let some (_, s0) := runT' (pushTemp v T? "joinDrop") stX then
                    let mut sc := s0
                    for q in drops do
                      match runT' (movedPlace 1000 q) sc with
                      | none => break
                      | some (q', s1) =>
                        -- lead121 (WT01, GATING; `OPEN.md` row 242): `DropNotWrappedTokG` at the DATA case of this drop
                        if let some (bad, prem, d) := wt01Check q' s1 then
                          tab := noteC tab "WT01 DropNotWrappedTokG (checker half): at the join's data drop, a binding holding the token through its wrappers after the access holds the bare token at the place"
                            bad (clsOf g r) w (exs d)
                          tab := noteC tab "WT01b (report) at WT01's drops: the premise met (the binding holds the token through its wrappers after the access)"
                            prem (clsOf g r) w (exs d)
                        match runT' (dropAtJoin 1000 q') s1 with
                        | none => break
                        | some (_, s2) =>
                          tab := korNote tab "KO07" "dropAtJoin (whole profile)" (profS s1) s1 s2 (clsOf g r) w (exs "the join's drop")
                          sc := s2
        -- ParamRootFitG (its own sites): at a callee body's entry (the frame's start), every binding passes the root test
        if (p.t matches .call ..) && r.startsWith "a run one call below" then
          let fr? := c.st.env[c.st.env.size - 1]?
          let badB : List Binding := match fr? with
            | some fr => fr.binds.toList.filter fun (b : Binding) => match Ochr.fitsWhy b.decl b.val with
              | none => false
              | some (_, some nm) => c.st.inds.any (·.name == nm)
              | some (_, none) => true
            | none => []
          tab := noteC tab "V06p ParamRootFitG: at a callee's frame start every binding passes the root test" (!badB.isEmpty)
            (clsOf g r) w (exs s!"{badB.take 1 |>.map fun (b : Binding) => s!"{b.hint.name} : {declStr b.decl} = {clip b.val.pp 60}"}")
        -- CallEnterG's checker side (the frame's start): one frame pushed over the call point, the counters grown, Inv
        if (p.t matches .call ..) && p.own.isSome && r.startsWith "a run one call below" then
          let bad := c.st.env.size != ps.env.size + 1 || !growsE ps c.st || (inv && cEB)
          tab := noteC tab "C01 CallEnterG (checker side): the callee's frame pushed over the call point, counters grown, Inv at the body's entry"
            bad (clsOf g r) w (exs s!"frames {ps.env.size}→{c.st.env.size}, grows {growsE ps c.st}, inv {!cEB}, from {prole}")
        -- PlaceDeclRootG (the deep fit's (T1)): the table reads each root variable of the top frame as its binding's
        -- reading, where a binding is pushed (a let's body, a callee's body)
        if r.startsWith "body" || r.startsWith "a run one call below" then
          let bs := match c.st.env[c.st.env.size - 1]? with | some fr => fr.binds | none => #[]
          let mut badR : List String := []
          for i in [0:bs.size] do
            let bd := bs[bs.size - 1 - i]!
            let d := (runT' (withLive true (placeDecl 1000 [] (.var i))) c.st).map (·.1)
            if d != some bd.decl then badR := badR ++ [s!"#{i}: {d.map declStr} vs {declStr bd.decl}"]
          tab := noteC tab "F11 PlaceDeclRootG: the table reads each root of the top frame as its binding's reading"
            (!badR.isEmpty) (clsOf g r) w (exs s!"{badR.take 2}")
        -- `let`: the push (LetPushG), the bound value's fit (EvalFitsT), the reading handed to the body (LetTailDecl)
        if (p.t matches .letIn ..) && prole == "rhs" && r.startsWith "body" && pinv then
          let bindOk := match topBind? c.st, pfl with
            | some bd, some (v0, T0) => bd.val == v0 && bd.ty == T0 && topBinds c.st == topBinds ps + 1 && c.st.env.size == ps.env.size
            | _, _ => false
          tab := noteC tab "F04 LetPushG (checker side): the pushed binding is the value in flight, and Inv holds after the push"
            (!bindOk || (inv && cEB)) (clsOf g r) w (exs s!"bind {bindOk}, inv {!cEB}; {(topBind? c.st).map fun bd => clip bd.val.pp 80}")
          if let some po := po? then
            if po.own == some true && po.hg.1.isNone && inv then
              let an := normE c.st
              let vs := [valueFits, proofCopy].filterMap fun cl => if ((cl.check an).filter (invKind cl)).isEmpty then none else some cl.name
              tab := noteC tab "F07 EvalFitsT's shadow: Inv's fits (V) and (C⋆) after a typed let's push" (!vs.isEmpty) (clsOf g r) w (exs s!"{vs}")
          tab := noteC tab "F08 LetTailDecl: the let's reading is its body's at the body's entry"
            (declOfAt p.st p.t != declOfAt c.st c.t) (clsOf g r) w
            (exs s!"{(declOfAt p.st p.t).map declStr} vs {(declOfAt c.st c.t).map declStr}")
        -- `;`: the discard (DropValueG), the reading handed to the second (SeqTailDecl)
        if (p.t matches .seq ..) && prole == "first" && r.startsWith "second" && pinv then
          let bad := !growsE ps c.st || !kd.isEmpty || ps.goal != c.st.goal || (inv && cEB)
          tab := noteC tab "F06 DropValueG (checker side): the discard keeps Kept, the goal, grows the counters, keeps Inv"
            bad (clsOf g r) w (exs s!"kept {kd}, goal {ps.goal != c.st.goal}, inv {!cEB}")
          tab := noteC tab "F09 SeqTailDecl: the sequence's reading is its second's at the second's entry"
            (declOfAt p.st p.t != declOfAt c.st c.t) (clsOf g r) w
            (exs s!"{(declOfAt p.st p.t).map declStr} vs {(declOfAt c.st c.t).map declStr}")
        -- lead89 (RULING-89-1): `KeptOrEnded` at the seq's discard (`dropValue` from the first's exit; inside it,
        -- `endLoansOfTopTemp` with the discarded value pushed)
        if (p.t matches .seq ..) && prole == "first" && r.startsWith "second" then
          if let some (v0, T0) := pfl then
            if let some (_, s1) := runT' (dropValue 1000 v0 T0) ps then
              tab := korNote tab "KO01" "dropValue (whole profile)" (profS ps) ps s1 (clsOf g r) w (exs "the seq's discard")
            if !(v0 matches .borrow ..) then
              if let some (_, s1) := runT' (pushTemp v0 T0 "dropValue") ps then
                if let some (_, s2) := runT' (endLoansOfTopTemp 1000) s1 then
                  tab := korNote tab "KO02" "endLoansOfTopTemp (whole profile)" (profS s1) s1 s2 (clsOf g r) w (exs "the seq's discard")
        -- lead89 (RULING-89-1): `KeptOrEnded` at `popFrame` (`popBody`'s: the result pushed on the frame below, the
        -- callee's frame popped), from a callee body's exit; floor: the entry profile's `dropLast`
        if r.startsWith "a run one call below" && c.st.env.size ≥ 2 then
          if let some (some (vB, TB), bB) := cex? then
            if bB.env.size ≥ 2 then
              if let some (_, s1) := runT' (pushTempAt (bB.env.size - 2) vB TB "popBody") bB then
                if let some (_, s2) := runT' (popFrame 1000) s1 then
                  tab := korNote tab "KO08" "popFrame (dropLast)" (profS s1).dropLast s1 s2 (clsOf g r) w (exs "a callee body's exit")
        -- lead89 (RULING-89-1): `KeptOrEnded` at `endBorrowArgs n` from the call point (the last argument pushed);
        -- floor `subTop (n+1)`
        if (p.t matches .call ..) && prole == "an argument" && r != "an argument" then
          if let (.call fh as _, some (vA, TA)) := (p.t, pfl) then
            tab := korArgs tab as.length ps vA TA (clsOf g r) w (exs "the call point")
            tab := korClose tab as.length ps vA TA (clsOf g r) w (exs "the call point")
            tab := uhRows tab fh as.length ps vA TA p.own pex?.isSome (clsOf g r) w (exs "the call point")
            -- lead92: CH01 at this call point too (a sub-run follows the last argument)
            if let some (_, stc) := runT' (pushTemp vA TA "evalCall") ps then
              let topN := ((stc.env[stc.env.size - 1]?).map (·.temps.size)).getD 0
              if topN ≥ as.length + 1 then
                let vs := (if stc.tailNext then ["tailNext"] else []) ++ stCleanViols stc ++ (if inv then invViolsE stc else [])
                tab := noteC tab "CH01 CallHeadArgsG (checker half): at the call point the tail flag is clear, the state clean, Inv"
                  (!vs.isEmpty) (clsOf g r) w (exs s!"{vs.take 3}")
            -- lead90 (RULING-90-1 (3)): `CallEntry.temps`, the front in checker form, to the callee body's start
            if r.startsWith "a run one call below" then
              if let some (_, sc) := runT' (pushTemp vA TA "evalCall") ps then
                let P := profS sc
                tab := korNote tab "KO14" "the call's front, to the callee body's start (subTop (n+1))"
                  (P.modify (P.length - 1) (· - (as.length + 1))) sc c.st (clsOf g r) w (exs "the front")
      prev := match cex? with
        | some (fl, b) => some (b, fl, r, !cXB, some c)
        | none => none
    -- lead110: CF01/CF02 at a call that SUCCEEDED with no sub-run one call below (`callFn` closed off at once or took
    -- the proof path; `cfRows` reads which at the call point, "none" otherwise) or whose last sub-run below FAILED (closed
    -- off after a stuck body). The call point: held from the seam after the last argument, or the last seam's own
    if let .call (.const g) as _ := p.t then
      let cfPt' : Option (MState × Value × Option Value) := match cfPt, prev with
        | some x, _ => some x
        | none, some (ps0, some (vA, TA), pr, _, _) =>
          if pr == "an argument" || (pr == "head" && as.isEmpty) then some (ps0, vA, TA) else none
        | _, _ => none
      tab := noteC tab s!"CF00b (report) every recorded call of a global (selection of CF01/CF02): a run below {cfAnyBelow} | the last below failed {cfBelowFail} | call point held {cfPt'.isSome} | succeeded {pex?.isSome} | head under check at entry {p.st.recStack.any (·.fn == .gfn g)} | arguments {as.length} | {ownStr p.own} | pre-pass flags {flagsAt p.st p.t}"
        true (clsOf pg "call") w (exs "")
      if cfBelowFail || !cfAnyBelow then
        if let (some (ps0, v0, T0), some (some (rv, rT?), rb)) := (cfPt', pex?) then
          tab := cfRows tab g as.length ps0 v0 T0 p.own cfBelowFail rv rT? rb s!"pre-pass flags {flagsAt p.st p.t}"
            (clsOf pg (if cfBelowFail then "a stuck body" else "no run below")) w (exs "the call point")
    -- the last seam: to the run's exit
    -- lead89 (RULING-89-1): `KeptOrEnded` at the last seam: the `let`'s drop (`dropTopBind`, and inside it
    -- `endLoansOfTopBind`, with the body's result pushed); the write (`assignPlace` at `subTop 1`, then `openWrite`, the
    -- value pushed); `endBorrowArgs` at a call whose last sub-run is an argument
    if let some (ps, some (vL, TL), prole, _, _) := prev then
      let gL := pg && (pex?.isSome)
      if (p.t matches .letIn ..) && prole.startsWith "body" then
        if let some (_, s1) := runT' (pushTemp vL TL "letIn") ps then
          if let some (_, s2) := runT' (dropTopBind 1000) s1 then
            tab := korNote tab "KO03" "dropTopBind (whole profile)" (profS s1) s1 s2 (clsOf gL prole) w (exs "the let's drop")
          let fT := s1.env.size - 1
          let tb? := (s1.env[fT]?).bind (·.binds.back?)
          if let some tb := tb? then
            if !(tb.val matches .borrow ..) then
              if let some (_, s2) := runT' (endLoansOfTopBind 1000 fT) s1 then
                tab := korNote tab "KO04" "endLoansOfTopBind (whole profile)" (profS s1) s1 s2 (clsOf gL prole) w (exs "the let's drop")
      if let .assign pl _ := p.t then
        if prole == "value" then
          if let some (_, s1) := runT' (pushTemp vL TL "assignPlace") ps then
            if let some (_, s2) := runT' (assignPlace 1000 pl) s1 then
              tab := korNote tab "KO09" "assignPlace (subTop 1)" (profS ps) s1 s2 (clsOf gL prole) w (exs "the write")
              if let some (_, s3) := runT' (openWrite 1000 pl) s2 then
                tab := korNote tab "KO06" "openWrite (whole profile)" (profS s2) s2 s3 (clsOf gL prole) w (exs "after the write")
      -- lead90 (job 3): the lending path's join (the drops, then `lendResult`) at a match whose declared type is a
      -- borrow, from the arm's exit to the match's exit, every vouched temporary below the same or ended (gating since
      -- lead91, RULING-91-1)
      if ((p.t matches .matchInd ..) || (p.t matches .matchNat ..)) && (prole.startsWith "arm" || prole.startsWith "an arm") &&
          (declOfAt p.st p.t matches some (.ref _)) then
        if let some (_, pb) := pex? then
          tab := korNote tab "KO16" "a borrow-typed match's join, the drops then the lend, from the arm's exit (whole profile)"
            (profS ps) ps pb (clsOf gL prole) w (exs "the join")
      if let .call fh as _ := p.t then
        if prole == "an argument" then
          tab := korArgs tab as.length ps vL TL (clsOf gL prole) w (exs "the call point (last seam)")
          tab := uhRows tab fh as.length ps vL TL p.own pex?.isSome (clsOf gL prole) w (exs "the call point (last seam)")
          -- lead92 (job 1, item 4): CH01 `CallHeadArgsG`'s checker half at the CALL POINT (the last argument pushed: the
          -- head and every argument held as temporaries, D115): the tail flag clear, the state clean and the arguments'
          -- returned types clean (`CallPtClean`), `Inv`
          if let some (_, stc) := runT' (pushTemp vL TL "evalCall") ps then
            let topN := ((stc.env[stc.env.size - 1]?).map (·.temps.size)).getD 0
            if topN ≥ as.length + 1 then
              let vs := (if stc.tailNext then ["tailNext"] else []) ++ stCleanViols stc ++ (if inv then invViolsE stc else [])
              tab := noteC tab "CH01 CallHeadArgsG (checker half): at the call point the tail flag is clear, the state clean, Inv"
                (!vs.isEmpty) (clsOf gL prole) w (exs s!"{vs.take 3}")
          tab := korClose tab as.length ps vL TL (clsOf gL prole) w (exs "the call point (last seam)")
        -- lead90 (RULING-90-1 (3)): `CallExitG`'s exit segment, from the callee body's end to the call's exit
        if prole.startsWith "a run one call below" then
          if let some (_, pb) := pex? then
            tab := korNote tab "KO15" "(report) the call's exit, from the callee body's end (the exit's profile)"
              (profS pb) ps pb (clsOf gL prole) w (exs "the exit")
    if let (some (_, pb), some (ps, _, prole, pinv, _)) := (pex?, prev) then
      if prole != "entry" then
        let sk := s!"{former p.t}: {prole} → exit"
        if inv then
          tab := noteC tab s!"Y05 Inv at the run's exit with the value in flight | {former p.t} after {prole}" pXB (clsOf pg prole) w (exs "")
        tab := noteC tab s!"Y06 counters grow at the run's last seam | {sk}" (!growsE ps pb) (clsOf pg prole) w (exs "")
        if (p.t matches .letIn ..) && p.own.isSome && prole.startsWith "body" && pinv then
          let bad := topTempsN pb != topTempsN ps || !growsE ps pb || (inv && pXB) ||
            !(keptE ps pb).all (· == "top readings") || topReadingsE pb != (topReadingsE ps).tail || ps.goal != pb.goal
          tab := noteC tab "F05 LetDropG (checker side): the drop keeps temps, mode, frames, stack, goal; pops one reading; keeps Inv"
            bad (clsOf pg prole) w (exs s!"temps {topTempsN ps}→{topTempsN pb}, kept {keptE ps pb}, inv {!pXB}")
  tab

/-- lead93 (RULING-93-1 (1)): a value a CHECKED run of `.val` TRUSTS (its arm tests nothing the reference's `strictVal`
tests): a bare `⋆` (not the checker-built `(⋆ : A)`, which has its own ascription arm), a constructor value, a closure,
a sealed program. `parent` is `valsUnder`'s position. -/
def trustedAt (v : Value) (parent : String) : Bool :=
  match v with
  | .proof => parent != "ascribe (term)"
  | .ind .. | .clo .. | .sealed _ => true
  | _ => false

def trustKind : Value → String
  | .proof => "⋆" | .ind .. => "a constructor value" | .clo .. => "a closure" | .sealed _ => "a sealed program"
  | _ => "?"

/-- A term embeds a value a checked run trusts (`Term.valsOk`'s positions, `valsUnder`). -/
def trustsT (t : Term) : Bool := (valsUnder "the root" t).any fun (v, q) => trustedAt v q

/-- lead93 (RULING-93-1 (1)): the ROOTS of trust: every CHECKED run on a term that trusts (`trustsT`) whose parent is
not itself a checked run on a trusting term, by the run that started it (the parent's former and flag, and the sub-run's
role: a private copy's first run, a run one call below, …; `sealedType?` where the run's term is the text of a sealed
program the parent embeds, with the frames reset to one). TR00: a trusting checked run at a public position at call
depth 0 (the declaration's own code, or a substitution into it: expected 0). -/
def trustPass (tab0 : Std.HashMap String CStat) (w : String)
    (closed : Array (OpenE × Option (Option (Value × Option Value) × MState))) : Std.HashMap String CStat := Id.run do
  let mut tab := tab0
  let mut byId : Std.HashMap Nat OpenE := {}
  for (o, _) in closed do byId := byId.insert o.id o
  for (o, ex?) in closed do
    if o.own != some true then continue
    let tr := trustsT o.t
    let pub0 := o.st.privateDepth == 0 && o.st.depth == 0
    let p? := o.par.bind byId.get?
    let ks := (((valsUnder "the root" o.t).filter fun (v, q) => trustedAt v q).map fun (v, q) => s!"{trustKind v} under {q}").eraseDups
    let gS := if gateOf o ex? then " | GATED" else ""
    let pvS := if o.st.privateDepth > 0 then "private" else "public"
    let starter := match p? with
      | none => "the top"
      | some p =>
        let sealedText := (valsUnder "" p.t).any fun (v, _) => match v with | .sealed s => s.unHead == o.t | _ => false
        s!"{former p.t} ({ownStr p.own}{if p.st.privateDepth > 0 then ", private" else ""}) → {roleIn p o}{if sealedText then ", the text of a sealed program it embeds (sealedType?)" else ""}{if o.st.env.size == 1 && p.st.env.size != 1 then ", frames reset to one" else ""}"
    let cls := s!"{former o.t} | {pvS} | {starter}{gS}"
    let prev := (closed.filter fun (q, _) => q.par == o.par && q.id < o.id).foldl (fun acc (q, _) => match acc with
      | some r => if r.id < q.id then some q else acc | none => some q) none
    let exS := s!"{w}: {former o.t} [{pvS}, depth {o.st.depth}, private depth {o.st.privateDepth}] trusts {ks.take 3}; parent {(p?.map fun p => clip (p.t.pp []) 120).getD "-"}; after the sibling {(prev.map fun q => s!"{former q.t} ({ownStr q.own}) {clip (q.t.pp []) 80}").getD "-"}; term {clip (o.t.pp []) 200}; chain {o.chain}"
    if pub0 then
      tab := noteC tab "TR00 (report) a checked run at a public position at call depth 0 whose term trusts (expected 0)" tr cls w exS
    if !tr then continue
    let root := match p? with
      | some p => !(p.own == some true && trustsT p.t)
      | none => true
    tab := noteC tab s!"TR01 (report) a ROOT of trust (a checked run on a term embedding a trusted value, its parent not one) | {starter}" root cls w exS
    tab := noteC tab s!"TR02 (report) every checked run on a term embedding a trusted value, by its first trusted kind | {ks.headD ""}" true cls w exS
    -- TR03: the HINT-DEPENDENT trust alone (a bare `⋆`): its roots, by starter (the hint-free kinds, a constructor
    -- value, a closure, a sealed program, are tested at any hint alike and can be a per-value entry condition)
    let star (u : Term) : Bool := (valsUnder "the root" u).any fun (v, q) => v == .proof && q != "ascribe (term)"
    if star o.t then
      -- TR05 (GATING; RULING-93-3 (1)): the thirteenth change EXCLUDES a checked run on a term embedding a bare `⋆`
      -- from the general statement (`typed = true → t.bareProof = false`); a COVERED run in that class is one the map
      -- must not count (0 today: the class's only starts are `sealedType?`'s re-runs, none at a covered run). The debt:
      -- `SealedRerunSimG` (OPEN.md)
      tab := noteC tab "TR05 the exclusion (RULING-93-3): a covered checked run whose term embeds a bare ⋆"
        (gateOf o ex?) cls w exS
      let rootS := match p? with
        | some p => !(p.own == some true && star p.t)
        | none => true
      tab := noteC tab s!"TR03 (report) a ROOT of a bare ⋆ (a checked run on a term embedding a bare ⋆, its parent not one) | {starter}" rootS cls w exS
  tab

/-- The sweep (`lake exe sweep --evalat [--private] [--noinv] [Block …]`). Every recorded entry of `eval` and of a
tail check, paired with its successful exit by the stack discipline (an exit closes the latest open entry with the
same term, flag and call depth; entries above it were abandoned by a caught failure). -/
def evalAtSweep (blocks : List (String × Block)) (priv inv : Bool) : IO UInt32 := do
  let cfg : Config := { recordEvals := true }
  let mut tab : Std.HashMap String CStat := {}
  let mut nRuns := 0
  let mut nPaired := 0
  let mut nSkipped := 0
  let mut nRows := 0
  let mut nExpected := 0
  for (bn, b) in blocks do
    let r := runWith (some Prelude) bn b cfg 2000000 (located := true)
    -- the whole program's declarations, by name: those of the LAST recorded state (a rejected declaration's own
    -- check holds it in its slot until it is rolled back, so the longest list need not be the program's)
    let gamma : List String := r.rows.foldl (fun g row => row.trace.foldl (fun g e => match e with
      | .evalRec _ _ _ _ _ st => st.inds.map (·.name)
      | _ => g) g) []
    for row in r.rows do
      nRows := nRows + 1
      if row.asExpected then nExpected := nExpected + 1
      let w := s!"{bn}.{row.name}"
      let mut stack : Array OpenE := #[]
      let mut nextId := 0
      let mut closed : Array (OpenE × Option (Option (Value × Option Value) × MState)) := #[]
      for e in row.trace do
        match e with
        | .evalRec false t own hg _ st =>
          let caller := match stack.back? with
            | some o => s!"{former o.t} ({ownStr o.own}{if o.st.depth < st.depth then ", a call below" else ""})"
            | none => "the top"
          let chain := if st.privateDepth == 0 then "" else match stack.back? with
            | some o => if o.st.privateDepth == 0 then s!"{former o.t} ({ownStr o.own}, depth {o.st.depth}) ⇒ private {former t} ({ownStr own}, depth {st.depth})" else o.chain
            | none => s!"the top ⇒ private {former t}"
          let fpo := if st.privateDepth == 0 then none else match stack.back? with
            | some o => if o.st.privateDepth == 0 then own else o.firstPrivOwn
            | none => own
          let te := match stack.back? with
            | some o => if o.own.isNone && own.isSome && o.st.depth == st.depth && o.t == t then some o.st else none
            | none => none
          stack := stack.push ⟨t, own, hg, st, caller, chain, fpo, te, nextId, stack.back?.map (·.id)⟩
          nextId := nextId + 1
        | .evalRec true t own _ fl st =>
          let idx := (List.range stack.size).reverse.find? fun i =>
            let o := stack[i]!
            o.own == own && o.st.depth == st.depth && o.t == t
          match idx with
          | some i =>
            for j in [i+1:stack.size] do closed := closed.push (stack[j]!, none)
            closed := closed.push (stack[i]!, some (fl, st))
            stack := stack.extract 0 i
          | none => pure ()
        | _ => pure ()
      for o in stack do closed := closed.push (o, none)
      let mut bads : Std.HashMap Nat (Bool × Bool) := {}
      for (o, ex?) in closed do
        if !priv && o.st.privateDepth > 0 then nSkipped := nSkipped + 1; continue
        nRuns := nRuns + 1
        if ex?.isSome then nPaired := nPaired + 1
        let (tab', eb, xb) := testRun tab inv gamma w o ex?
        tab := tab'
        bads := bads.insert o.id (eb, xb)
      tab := seamPass tab priv inv gamma w closed bads
      tab := trustPass tab w closed
  IO.println s!"lake exe sweep --evalat{if priv then " --private" else ""}{if inv then "" else " --noinv"} (dev tooling, lead77): {blocks.length} blocks, {nRows} verdicts, {nExpected} as expected"
  IO.println s!"recorded runs tested: {nRuns} ({nPaired} with a successful exit); inside private copies, not tested: {nSkipped}"
  let keys := (tab.toList.map (·.1)).toArray.qsort (· < ·)
  let mut holes := false
  for k in keys do
    let c := tab.getD k {}
    if k.startsWith "VAL " then
      IO.println s!"{k}: {c.tested}"
      continue
    IO.println s!"{k}: tested {c.tested}, violated {c.viol}, at gated runs {c.gviol}"
    if c.viol > 0 then
      -- a violation at a GATED run fails the sweep: not the mode's own row, not a report, not a hole primitive (a
      -- program with a hole is outside the theorem, `NoHoles`)
      if c.gviol > 0 && !k.startsWith "~" && !k.startsWith "E01" && !k.startsWith "T01" && !k.contains "(report)" &&
          !k.contains "hasHolePrim" then holes := true
      for x in c.ex do IO.println s!"    e.g. {x}"
      let cls := c.byClass.qsort (fun x y => x.2 > y.2)
      for (k', m) in cls.toList.take (if k.startsWith "Z00" then cls.size else 40) do
        IO.println s!"    class {k'}: {m}"
        if let some (_, x) := c.clsEx.find? (·.1 == k') then IO.println s!"        first: {x}"
      if cls.size > 40 && !k.startsWith "Z00" then IO.println s!"    … {cls.size - 40} more classes"
  IO.println (if holes then "evalat: FAILED: a violation at a gated run (above, `at gated runs` > 0)"
    else "evalat: no violation at a gated run")
  pure (if holes then 1 else 0)

end Sweep

def main (args : List String) : IO UInt32 :=
  if args.head? == some "--evalat" then
    let flags := args.tail.filter (·.startsWith "--")
    let names := args.tail.filter (!·.startsWith "--")
    Sweep.evalAtSweep ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      names.isEmpty || names.contains n) (flags.contains "--private") (!flags.contains "--noinv") else
  if args.head? == some "--typed" || args.head? == some "--typed-deep" then
    Sweep.typedSweep ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) (args.head? == some "--typed-deep") else
  if args == ["--probes"] then Sweep.sweep Sweep.probes else
  if args == ["--ends"] then Sweep.endProbe (Ochr.Registry.programs ++ Ochr.Registry.caseStudies) else
  if args == ["--ends", "--probes"] then Sweep.endProbe Sweep.probes else
  if args.head? == some "--deep" || args.head? == some "--deep-private" then
    Sweep.sweep ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) (deep := true) (deepPrivate := args.head? == some "--deep-private") else
  if args.head? == some "--readings" || args.head? == some "--readings-private" then
    Sweep.readings ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) (args.head? == some "--readings-private") else
  if args.head? == some "--door" || args.head? == some "--door-private" then
    Sweep.door ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) (args.head? == some "--door-private") else
  if args.head? == some "--readings-dump" then
    Sweep.readings ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) false (dump := true) else
  if args.head? == some "--readings-places" then
    Sweep.readings ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) false (places := true) else
  if args.head? == some "--fields" || args.head? == some "--fields-private" then
    Sweep.fields ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) (args.head? == some "--fields-private") else
  if args.head? == some "--pushes" then
    Sweep.pushes ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies ++ Sweep.probes).filter fun (n, _) =>
      args.tail.isEmpty || args.tail.contains n) else
  Sweep.sweep ((Ochr.Registry.programs ++ Ochr.Registry.caseStudies).filter fun (n, _) => args.isEmpty || args.contains n)
