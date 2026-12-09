import Ochr.Meaning.Steps.Machine.Clean.Attr
import Ochr.Meaning.Steps.Machine.Clean.End

/-!
# `clean_walk`: the closure of `CleanInA`, by the head of the computation (mc4, 2026-12-06)

`keeps_go`'s walk (`Keeps/Tactic.lean`) for `CleanInA A x Q`. At each goal the head of the computation picks: a join
point (a `let` in the computation is extracted into the context, and a call of one is unfolded where it is met, so the
join points are never copied to every exit); a match on a constructor reduced, any other split; the field of the
induction hypothesis named after the function; the `@[cleanA]` lemmas registered for the head; a local hypothesis (a
continuation). A bind is `cleanInA_bind` (re-anchoring: the callee's postcondition becomes a hypothesis of the rest).
Every other goal (a precondition, a postcondition) is a side goal for `clean_go`. It never fails; open goals are left.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Lean Meta Elab Tactic

attribute [cleanA] cleanInA_bind cleanInA_get_bind
attribute [cleanA] cleanInA_err cleanInA_exhausted cleanInA_throw cleanInA_stuckNow cleanInA_stuckOn
attribute [cleanA] cleanInA_ite cleanInA_dite cleanInA_discard cleanInA_tryCatch cleanInA_catchStuck
attribute [cleanA] cleanInA_withErased cleanInA_fire cleanInA_lookupInd cleanInA_getAt cleanInA_setAt cleanInA_tyAt
attribute [cleanA] cleanInA_lendV cleanInA_lendEnv cleanInA_canonNeutral cleanInA_mapState
attribute [cleanA] cleanInA_pure

/-- Close `OnAnchorC A t` from a hypothesis `OnAnchorC A s` when `t` is `s` written at fields "clean" does not read (a
flag, the log), or at a place with a clean value. -/
def closeAnchorC (g : MVarId) : TacticM Unit := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if !ty.consumeMData.isAppOfArity ``OnAnchorC 2 then continue
    let h ← Term.exprToSyntax d.toExpr
    for stx in [← `(tactic| exact OnAnchorC.trans $h (OnAnchorC.of_eqs ($h).clean rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)),
                ← `(tactic| exact OnAnchorC.of_eqs ($h).clean rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),
                ← `(tactic| exact $(mkIdent `Ochr.Meaning.Steps.Form.Master.OnAnchorC.withEnv) $h (by assumption)),
                ← `(tactic| exact $h)] do
      let ok ← (do setGoals [g]; evalTactic stx; pure true) <|> pure false
      if ok then return
    -- the environment replaced by a start environment clean at the anchor (`popBody`)
    for d2 in ← getLCtx do
      if d2.isImplementationDetail then continue
      let h2 ← Term.exprToSyntax d2.toExpr
      let ok ← (do
        setGoals [g]
        evalTactic (← `(tactic| exact $(mkIdent `Ochr.Meaning.Steps.Form.Master.OnAnchorC.withEnv) $h ($h2 _ rfl)))
        pure true) <|> pure false
      if ok then return
  throwError "no anchor"

/-- Apply the first local hypothesis whose conclusion is a `CleanInA` goal's (a continuation's). -/
def applyCleanHyp (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ok ← forallTelescopeReducing ty fun _ c => pure (c.getAppFn.constName? == some ``CleanInA)
    if !ok then continue
    let r ← observing? (g.apply d.toExpr)
    if let some gs := r then return gs
  throwError "no hypothesis"

/-- Instantiate every hypothesis `h : ∀ v, some x = some v → Q v` (an optional value's or type's cleanliness, once the
option is known to be `some x`) at `x`, as a new hypothesis `Q x`. -/
def cleanInst (g : MVarId) : TacticM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let e ← observing? (do
      let r ← Term.elabTerm (← `($(← Term.exprToSyntax d.toExpr) _ rfl)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let r ← instantiateMVars r
      if r.hasExprMVar then throwError "mvar"
      pure r)
    if let some r := e then
      let (_, g') ← (← g.assert `hinst (← inferType r) r).intro1P
      g := g'
    -- `h : ∀ x ∈ l, P x` at every `m : a ∈ l` in context
    for d2 in ← getLCtx do
      if d2.isImplementationDetail then continue
      if !(← instantiateMVars d2.type).consumeMData.isAppOfArity ``Membership.mem 5 then continue
      let e2 ← observing? (do
        let r ← Term.elabTerm (← `($(← Term.exprToSyntax d.toExpr) _ $(← Term.exprToSyntax d2.toExpr))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let r ← instantiateMVars r
        if r.hasExprMVar then throwError "mvar"
        pure r)
      if let some r := e2 then
        let (_, g') ← (← g.assert `hmem (← inferType r) r).intro1P
        g := g'
  pure g

/-- Split every conjunction among the hypotheses (repeatedly). -/
partial def splitAnds (g : MVarId) : TacticM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitAnds gs[0].mvarId
  pure g

/-- Decompose the hypotheses that say a constructor application is clean into its parts' cleanliness (a copy of each,
opened by the constructor lemmas of "clean"), then split the conjunctions. -/
def cleanDecomp (g0 : MVarId) : TacticM MVarId := do
  -- first, copies of the clean hypotheses rewritten by the equations `split` left (`heq : g.ty = Value.tPi …`)
  let mut g ← splitAnds g0
  let ctx ← g.withContext getLCtx
  for e in ctx do
    if e.isImplementationDetail then continue
    let ety ← g.withContext (instantiateMVars e.type)
    let some (_, lhs, rhs) := ety.consumeMData.eq? | continue
    if lhs.isFVar || !(rhs.getAppFn.constName?.map (·.getPrefix == ``Value) |>.getD false) then continue
    for d in ctx do
      if d.isImplementationDetail then continue
      let c := (← g.withContext (instantiateMVars d.type)).consumeMData.getAppFn.constName?
      if !(c == some ``ValClean || c == some ``TyClean || c == some ``SensOk || c == some ``GDefClean) then continue
      setGoals [g]
      let ok ← g.withContext (do
        let h ← Term.exprToSyntax d.toExpr
        let q ← Term.exprToSyntax e.toExpr
        evalTactic (← `(tactic| have hrw := $h; unfold GDefClean at hrw; rw [$q:term] at hrw))
        pure true) <|> (g.withContext (do
        let h ← Term.exprToSyntax d.toExpr
        let q ← Term.exprToSyntax e.toExpr
        evalTactic (← `(tactic| have hrw := $h; rw [$q:term] at hrw))
        pure true)) <|> pure false
      if ok then g ← getMainGoal
  g ← splitAnds g
  let g1 := g
  g1.withContext do
  let mut g := g1
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some c := ty.getAppFn.constName? | continue
    if !(c == ``ValClean || c == ``TyClean || c == ``SensOk) then continue
    let v := ty.appArg!.consumeMData
    let some vc := v.getAppFn.constName? | continue
    if !(vc.getPrefix == ``Value) then continue
    setGoals [g]
    let h ← Term.exprToSyntax d.toExpr
    let ok ← (do
      evalTactic (← `(tactic| have hdec := $h; simp only [valClean_ind, valClean_tInd, valClean_tEq, valClean_tRef,
        valClean_succ, valClean_borrow, valClean_gloan, valClean_sealed, valClean_clo, valClean_tPi, sensOk_iff,
        tyClean_iff, noLoan_ind, noLoan_tInd] at hdec))
      pure true) <|> pure false
    if ok then g ← getMainGoal
  splitAnds g

/-- One step of the walk on the main goal. Throws if no rule applies. -/
def cleanStep (ih? : Option Name) (mvTrue : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  if t.isForall || t.isLet then
    evalTactic (← `(tactic| intro))
    return
  match t.getAppFn.constName? with
  | some ``And => evalTactic (← `(tactic| constructor))
  | some ``True => evalTactic (← `(tactic| trivial))
  | some ``OnAnchorC => closeAnchorC g; setGoals []
  | some ``CMono => evalTactic (← `(tactic| first | exact cmono_val | exact cmono_ty | exact cmono_true |
      exact fun _ _ _ h hq => by first | exact hq.mono h | exact ⟨hq.1.mono h, hq.2.mono h⟩ | trivial))
  | some ``CleanInA =>
    let args := t.getAppArgs
    let x := args[2]!.consumeMData
    let setX (x' : Expr) : TacticM Unit := do
      replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 2 x'))]
    if x.isLet then
      evalTactic (← `(tactic| extract_lets))
      return
    if x.isHeadBetaTarget then
      setX x.headBeta
      return
    let fn := x.getAppFn
    if fn.isFVar then
      if let some v ← fn.fvarId!.getValue? then
        setX (v.beta x.getAppArgs)
        return
      replaceMainGoal (← applyCleanHyp g)
      return
    let some f := fn.constName? | throwError "clean_step: no constant head in {x}"
    if (← getMatcherInfo? f).isSome then
      match ← reduceMatcher? x with
      | .reduced x' => setX x'
      | _ => evalTactic (← `(tactic| split))
      return
    if let some ih := ih? then
      let ihDecl ← getLocalDeclFromUserName ih
      let ihTy ← whnfR (← instantiateMVars ihDecl.type)
      if let some S := ihTy.getAppFn.constName? then
        if isStructure (← getEnv) S then
          let fld := f.componentsRev.head!
          if (getStructureFields (← getEnv) S).contains fld then
            let proj := mkIdent (ih ++ fld)
            -- the field's own postcondition, or weakened to the goal's (a side goal)
            evalTactic (← `(tactic| first | apply $proj | (apply CleanInA.post'; apply $proj)))
            return
    for lem in cleanALemmas (← getEnv) f do
      let ok ← (do
        let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal gs; pure true) <|> pure false
      if ok then return
    -- a lemma whose postcondition is weaker-stated: weaken to the goal's
    for lem in cleanALemmas (← getEnv) f do
      let ok ← (do
        let l := mkIdent lem
        setGoals [g]
        evalTactic (← `(tactic| (apply CleanInA.post'; apply $l)))
        pure true) <|> pure false
      if ok then return
    let ok ← (do replaceMainGoal (← applyCleanHyp g); pure true) <|> pure false
    if ok then return
    -- a read-only leaf: it keeps the state (`Slice.Keep`, by `keep_go` after unfolding), its result unconstrained
    let ok ← (do
      setGoals [g]
      let fi := mkIdent f
      evalTactic (← `(tactic| set_option maxHeartbeats 20000 in (refine cleanInA_of_keep ?_ (fun _ _ _ => trivial); unfold $fi:ident; keep_go; done)))
      pure true) <|> pure false
    if ok then return
    throwError "clean_step: no rule for {f}"
  | _ =>
    -- `clean_walk!` (mc7): an unassigned postcondition applied to a value (the result of a branch of an `if` whose
    -- tails were rejoined, `pure v`) is `True`, not unified with whatever hypothesis `assumption` meets first
    if mvTrue && t.getAppFn.isMVar then
      let mv := t.getAppFn.mvarId!
      if !(← mv.isAssigned) then
        let v ← forallTelescope (← inferType t.getAppFn) fun xs _ => mkLambdaFVars xs (mkConst ``True)
        mv.assign v
        evalTactic (← `(tactic| trivial))
        return
    -- mc13 (design (α)): a side or a compared value (`SideClean`) is asked as a clean TYPE first, which every step closed
    -- before the change proved; an evaluation's value (no borrow below its root only) is then the hand proof's
    let g ← (do
      setGoals [g]
      evalTactic (← `(tactic| refine Ochr.Meaning.Steps.Form.Master.TyClean.side ?_))
      getMainGoal) <|> pure g
    setGoals [g]
    let popB := mkIdent `Ochr.Meaning.Steps.Form.Master.FrClean.popBind
    let ok ← (do evalTactic (← `(tactic| first
      | clean_go
      | contradiction
      | exact tyClean_bot'.1
      | exact FrClean.default _
      | exact $popB (by assumption)
      | (refine ‹CMono _› _ _ _ ?_ ‹_›; clean_facts; omega))); pure true) <|> pure false
    if ok then return
    let g' ← cleanInst g
    setGoals [g']
    let ok ← (do evalTactic (← `(tactic| clean_go)); pure true) <|> pure false
    if ok then return
    -- a part of a clean term (any `TermClean` hypothesis); a part of a clean value (decomposed)
    let ofSub := mkIdent `Ochr.Meaning.Steps.Form.Master.TermClean.of_sub
    let trySub (g : MVarId) : TacticM Bool := g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if !(← instantiateMVars d.type).consumeMData.isAppOfArity ``TermClean 2 then continue
        let h ← Term.exprToSyntax d.toExpr
        let ok ← (do
          setGoals [g]
          evalTactic (← `(tactic| first
            | refine TermClean.mono ($ofSub $h ?_) ?_
            | refine ValClean.mono (termClean_val.1 ($ofSub (u := Term.val _) $h ?_)) ?_))
          let gs ← getGoals
          if gs.length != 2 then throwError "of_sub"
          setGoals [gs[0]!]
          evalTactic (← `(tactic| (intro P hP; simp [Term.anyAtom, Term.anyAtomList, Term.anyAtomArms, hP])))
          if !(← getGoals).isEmpty then throwError "of_sub: open"
          setGoals [gs[1]!]
          evalTactic (← `(tactic| clean_facts))
          evalTactic (← `(tactic| omega))
          pure true) <|> pure false
        if ok then return true
      pure false
    if ← trySub g' then return
    let g'' ← cleanDecomp g'
    let g'' ← cleanInst g''
    setGoals [g'']
    let ok ← (do evalTactic (← `(tactic| first | clean_go | exact tyClean_iff.2 ⟨by clean_go, by assumption⟩)); pure true)
      <|> pure false
    if ok then return
    if ← trySub g'' then return
    throwError "side goal"

/-- The walk to the end: every goal is walked until no rule applies. -/
partial def cleanGo (ih? : Option Name) (mvTrue : Bool := false) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    -- no error recovery: a failing alternative must fail, not become `sorry`
    let ok ← (do withoutRecover (Term.withoutErrToSorry (cleanStep ih? mvTrue)); pure true) <|> pure false
    if ok then
      cleanGo ih? mvTrue
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

/-- A postcondition left unassigned (a callee whose lemma fixes none) is `True`. -/
def assignTrue (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let ok ← forallTelescope ty fun xs b => do
    if b.isProp && b.isSort then
      g.assign (← mkLambdaFVars xs (mkConst ``True)); pure true
    else pure false
  pure ok

def cleanWalk (ih? : Option Name) (mvTrue : Bool := false) : TacticM Unit := do
  cleanGo ih? mvTrue
  let gs ← getGoals
  setGoals (← gs.filterM fun g => do pure !(← assignTrue g))
  -- the goals whose postcondition just became `True`
  if (← getGoals).length < gs.length then cleanGo ih? mvTrue

elab "clean_walk" : tactic => cleanWalk none
elab "clean_walk" ppSpace colGt ih:ident : tactic => cleanWalk (some ih.getId)
/-- The walk over a computation whose duplicated tails were rejoined (`ite_bind_rejoin*`, `Clean/EvalCore3.lean`): an
`if` bound by `>>=` gets an unassigned postcondition, fixed by the branch the walk meets first (a callee's field or
lemma), and `True` where a branch is `pure v` with nothing to fix it (mc7). -/
elab "clean_walk!" ppSpace colGt ih:ident : tactic => cleanWalk (some ih.getId) true

end Ochr.Meaning.Steps.Form.Master
