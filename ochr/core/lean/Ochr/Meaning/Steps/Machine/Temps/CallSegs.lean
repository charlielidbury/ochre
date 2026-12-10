import Ochr.Machine

/-!
# `callFn`'s segments, as the checker writes them (mc14; handoff "mc12" item 3)

`callFn`'s lines cut at the points where `CallUnderCheckG`'s clause (closing off is quiet: the waiting temporaries kept
or ended, KO12) needs a different fact: the FRONT before the second `callTemps` (`callFrontA`: the head's type, the
call's type, [Rec]'s test, the class and kind; `callMarks`: [Lend]'s marks), the closing off (`closeCall` itself), and
the TAIL (`callTail`: the result's lending, the flags, the deferred type), and `callFn` re-assembled from them
(`callFnSeg`). Each body is `callFn`'s own text, verbatim. They import only the checker.

NOT YET TIED TO THE CODE (mc14): `callFn (m + 1) … = callFnSeg m …` is NOT `rfl` (the do-elaborator's join points
differ: `callFn`'s continuation after the front is inlined into the front's branches, `callFnSeg`'s is a bind on a
tuple), and `simp only [bind_assoc, pure_bind]` after unfolding both does not close it: it zeta-expands `callFn`'s join
points into a term ~100 times the size of `callFnSeg`'s normal form (the tuple's `match` is not reduced on that side).
The tie owed is a run inversion (`Runs.bind_inv` and `split` at `callFn`'s own lines, as `Machine.runs_joinEnds_inv`)
that re-folds each segment's run; see the handoff's section "mc14".
-/

namespace Ochr.Meaning.Steps.Machine.CallSegs

open Ochr

/-- `callFn`'s front, from the head's type to the erased call's test (the main path: the head is not `⋆`): returns the
head's Π-type, the call's type `B`, the declared kind and the class. -/
def callFrontA (m : Nat) (typed : Bool) (fT : Option Value) (fv : Value) (ws : Array Value)
    (tys : Array (Option Value)) (cls? recUid? : Option Nat) (res : DeclInfo) (want defer : Bool) :
    M (Value × Option Value × Kind × Nat) := do
  let piTy ← funType m fv fT
  let later := !typed && want && defer && !(res matches .ref _)
  if later then discard (callPi piTy ws.size)
  let B ← if typed then some <$> callType m piTy ws tys
    else if want && !later then some <$> declCallType m piTy ws else pure none
  let setLater : M Unit := modify fun s => { s with callTyLater := if later then some (piTy, ws.toList) else none }
  setLater
  if typed then
    trace fun _ => s!"[Call-type] {fv}({", ".intercalate (ws.toList.map toString)}) : {B.getD .bot}"
    recCheck fv ws recUid?
  let clsTy := (← funType? m fv none).getD piTy
  let kind ← declKind m clsTy
  let cls ← match cls? with
    | some k => pure k
    | none => fnClass m clsTy
  let kind := if kind == .prop then Kind.data else kind
  if cls != 0 then wholeBorrowArgs ws "an erased call"
  pure (piTy, B, kind, cls)

/-- `callFn`'s [Lend] marks: the label `g` the result will be lent, and the marks of the places its borrow arguments
lend. -/
def callMarks (m : Nat) (kind : Kind) (ws : Array Value) : M (Option Nat) := do
  let lent := if kind == .ref then ws.toList.filterMap (fun | .borrow l _ => some l | _ => none) else []
  let g? ← if lent.isEmpty then pure none else some <$> freshLoan
  if let some g := g? then
    fire .Lend fun _ => s!"the result is lent every place its {lent.length} borrow argument(s) lend"
    for l in lent do lendEnv m (.mark l g)
  pure g?

/-- `callFn`'s deferred type (`setLater`), as `callFrontA` writes it and the tail writes it again. -/
def callSetLater (typed want defer : Bool) (res : DeclInfo) (piTy : Value) (ws : Array Value) : M Unit :=
  modify fun s => { s with callTyLater :=
    if !typed && want && defer && !(res matches .ref _) then some (piTy, ws.toList) else none }

/-- `callFn`'s tail after the body or the closing off: the result lent where the marks said (`.into k g`, or the marks
ended), the flags, the deferred type, the unit's η. -/
def callTail (m : Nat) (g? : Option Nat) (r : Value) (B resTy : Option Value) (cls : Nat) (res : DeclInfo)
    (setLater : M Unit) : M (Value × Option Value) := do
  let r ← match g?, r with
    | some g, .borrow k _ => do
      if k == g then pure r else
      pushTemp r (B <|> resTy) "callFn"
      lendEnv m (.into k g)
      popTemp
    | some g, _ => do
      pushTemp r (B <|> resTy) "callFn"
      lendEnv m (.ended g [])
      popTemp
    | none, _ => pure r
  let r := if cls == 2 then Value.proof else r
  setFlags (cls != 0, cls == 2)
  setLater
  pure (etaUnit res r, B)

/-- **`callFn` at its segments**: `callFn`'s text with the front, the marks and the tail as the segments above, and
everything else verbatim (the head read twice, the proof's and the erased call's early returns, the closing off and the
in-place path). Owed: its tie to `callFn` at `m + 1` (the header). -/
def callFnSeg (m : Nat) (typed : Bool) (fT : Option Value) (n : Nat) (tys : Array (Option Value)) (head : Bool)
    (cls? recUid? : Option Nat) (res : DeclInfo) (fills : Array Bool) (want defer : Bool) (resTy : Option Value) :
    M (Value × Option Value) := do
  let f0 ← topIdx
  let (fv, ws) ← callTemps f0 n
  if let some i := ws.findIdx? (· == .bot) then
    err s!"[Call] argument {i + 1} is ⊥ at the call point (a later argument ended its borrow): an argument not of the parameter's type"
  if fv == .proof then
    let B ← if typed then some <$> callType m (← funType m fv fT) ws tys
      else if want then some <$> declCallType m (← funType m fv fT) ws else pure none
    endBorrowArgs m n
    setFlags (true, true)
    return (.proof, B)
  let (piTy, B, kind, cls) ← callFrontA m typed fT fv ws tys cls? recUid? res want defer
  if cls == 2 then
    endBorrowArgs m n
    setFlags (true, true)
    return (.proof, B)
  let g? ← callMarks m kind ws
  let (fv₂, ws₂) ← callTemps f0 n
  let closesOff ← match fv₂ with
    | .abs _ | .sealed _ => pure true
    | _ => underCheck fv₂
  let r ← if closesOff then (if head then stuckNow else closeCall m n kind res fills tys)
    else match fv₂ with
    | .gfn _ | .clo _ _ _ =>
      let (cs, t, rd) ← fixOf fv₂
      catchStuck (runBody m fv₂ cs t rd ws₂ B) fun on =>
        if head then throw (.stuck on) else closeCall m n kind res fills tys
    | _ => err s!"call of {fv₂}, which is not a function"
  callTail m g? r B resTy cls res (callSetLater typed want defer res piTy ws)

end Ochr.Meaning.Steps.Machine.CallSegs
