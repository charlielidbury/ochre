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

/-- One step of the walk on the main goal. Throws if no rule applies. -/
def cleanStep (ih? : Option Name) : TacticM Unit := do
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
            evalTactic (← `(tactic| apply $proj))
            return
    for lem in cleanALemmas (← getEnv) f do
      let ok ← (do
        let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal gs; pure true) <|> pure false
      if ok then return
    let ok ← (do replaceMainGoal (← applyCleanHyp g); pure true) <|> pure false
    if ok then return
    throwError "clean_step: no rule for {f}"
  | _ => evalTactic (← `(tactic| clean_go))

/-- The walk to the end: every goal is walked until no rule applies. -/
partial def cleanGo (ih? : Option Name) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    let ok ← (do cleanStep ih?; pure true) <|> pure false
    if ok then
      cleanGo ih?
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

elab "clean_walk" : tactic => cleanGo none
elab "clean_walk" ppSpace colGt ih:ident : tactic => cleanGo (some ih.getId)

end Ochr.Meaning.Steps.Form.Master
