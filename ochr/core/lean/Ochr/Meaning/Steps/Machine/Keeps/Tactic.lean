import Ochr.Meaning.Steps.Machine.Keeps.Attr
import Ochr.Meaning.Steps.Machine.Keeps.Core
import Ochr.Meaning.Steps.Machine.Tactic

/-!
# `keeps_go`: the closure of `KeepsIn`, by the head of the computation (lead53, docs/31 D308)

`grows_go`'s walk (`Steps/Machine/Tactic.lean`) for `KeepsIn A x`: at each goal the head constant of the computation
picks the `@[keeps]` lemmas registered for it, or the field of the induction hypothesis named after it. The side goals
are closed by the anchor's facts: a write that keeps the tables keeps `OnAnchor` (`OnAnchor.of_eqs` with `rfl`s), a
state read keeps the shape (`TabOk`, from its `OnAnchor`), and a restore of a state read earlier needs the anchors'
chain of growth (`TablesGrow saved A`, by `TablesGrow.trans` along the hypotheses `OnAnchor`).
-/

namespace Ochr.Meaning.Steps.Machine

open Lean Meta Elab Tactic

attribute [keeps] keepsIn_bind
attribute [keeps] keepsIn_get_bind
attribute [keeps] keepsIn_enterWorld_bind
attribute [keeps] keepsIn_get_restore
attribute [keeps] keepsIn_pure keepsIn_err keepsIn_exhausted keepsIn_throw keepsIn_stuckNow keepsIn_stuckOn
attribute [keeps] keepsIn_ite keepsIn_dite keepsIn_map keepsIn_discard keepsIn_get
attribute [keeps] keepsIn_forIn_range keepsIn_forIn_array keepsIn_forIn_list
attribute [keeps] keepsIn_forIn_list_mem
attribute [keeps] keepsIn_mapM_list keepsIn_mapM_array keepsIn_anyM_list keepsIn_allM_list keepsIn_foldlM_list
attribute [keeps] keepsIn_mapM_list_mem keepsIn_mapM_option
attribute [keeps] keepsIn_tryCatch keepsIn_tryCatchThe keepsIn_onFail keepsIn_catchStuck keepsIn_locateErrors
attribute [keeps] keepsIn_tick keepsIn_modifyThe_log keepsIn_getThe_fuel
attribute [keeps] keepsIn_withLive keepsIn_withErased keepsIn_withErasedIf keepsIn_withRuntime keepsIn_withCopying
attribute [keeps] keepsIn_restoreKeep keepsIn_restoreNames keepsIn_exitWorld keepsIn_inWorld keepsIn_privately keepsIn_inStatement
attribute [keeps] keepsIn_freshLoan keepsIn_underCheck
attribute [keeps] keepsIn_modify keepsIn_set

/-- The `KeepsIn` conclusions a proof `e : T` gives: `T`'s binders and `have`s opened into
metavariables, and a conjunction split into its two sides. -/
partial def keepsConcls (e : Expr) : MetaM (List (Expr × Array Expr × Expr)) := do
  let (mvs, c) ← openHyp (← instantiateMVars (← inferType e))
  let pf := mkAppN e mvs
  if c.isAppOfArity ``And 2 then
    let l ← keepsConcls (← mkAppM ``And.left #[pf])
    let r ← keepsConcls (← mkAppM ``And.right #[pf])
    return (l ++ r).map fun (p, ms, c) => (p, mvs ++ ms, c)
  if c.getAppFn.constName? == some ``KeepsIn then return [(pf, mvs, c)]
  return []

/-- Apply the first local hypothesis (or one side of a conjunction) whose conclusion is a
`KeepsIn` and that applies (its binders, `have`s included, opened at reducible transparency). -/
def applyKeepsHyp (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let st ← saveState
    let cs ← (keepsConcls d.toExpr) <|> pure []
    for (pf, mvs, concl) in cs do
      let s ← saveState
      if ← withReducible (isDefEq concl target) then
        g.assign (← instantiateMVars pf)
        let gs ← mvs.toList.filterMapM fun m => do
          let m := m.mvarId!
          if ← m.isAssigned then pure none else pure (some m)
        return gs
      s.restore
    st.restore
  throwError "apply_keeps_hyp: no hypothesis applies"

elab "apply_keeps_hyp" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← applyKeepsHyp g)

/-- A write of the state that keeps the tables keeps the shape, anchored at the state written over. -/
theorem OnAnchor.anchor_of_eqs {B s s' : MState} (h : OnAnchor B s) (e₁ : s'.globals = s.globals) (e₂ : s'.inds = s.inds)
    (e₃ : s'.absDecl = s.absDecl) (e₄ : s'.nextAbs = s.nextAbs) (e₅ : s'.nextLoan = s.nextLoan)
    (e₆ : s'.absTy = s.absTy) : OnAnchor s s' :=
  ⟨tablesGrow_of_eq e₁ e₂ e₃ e₄ e₅, h.2.of_eqs e₆ e₃ e₄⟩

/-- Apply the lemma `lem` to `g`, its hypothesis `OnAnchor _ _` given by `h`, and close every other goal it leaves by
`rfl`; undo and answer `false` if that fails. -/
def applyRefls (g : MVarId) (lem : Name) (h : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    let mut rest : List MVarId := []
    let mut used := false
    for g' in gs do
      let ty ← instantiateMVars (← g'.getType)
      if ty.isAppOfArity ``OnAnchor 2 && !used then
        unless ← isDefEq (mkMVar g') h do throwError "applyRefls: the hypothesis does not fit"
        used := true
      else rest := rest ++ [g']
    for g' in rest do
      unless ← g'.isAssigned do g'.refl
    return true
  catch _ =>
    s.restore
    return false

/-- The local hypotheses `OnAnchor P Q`. -/
def anchorHyps : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.consumeMData.isAppOfArity ``OnAnchor 2 then out := out.push d.toExpr
  return out

/-- Close `OnAnchor A Y` from a hypothesis `OnAnchor A' Z` whose state `Y` keeps the tables of: the same anchor
(`OnAnchor.of_eqs`), or `Z` itself as the anchor (`OnAnchor.anchor_of_eqs`). -/
def closeAnchor (g : MVarId) : MetaM Unit := g.withContext do
  for h in ← anchorHyps do
    if ← applyRefls g ``OnAnchor.of_eqs h then return
    if ← applyRefls g ``OnAnchor.anchor_of_eqs h then return
  throwError "close_anchor: no hypothesis gives {← g.getType}"

/-- Close `TabOk X` from a hypothesis `OnAnchor _ X`. -/
def closeTabOk (g : MVarId) : MetaM Unit := g.withContext do
  for h in ← anchorHyps do
    let s ← saveState
    let pf ← mkAppM ``And.right #[h]
    if ← isDefEq (← inferType pf) (← g.getType) then
      g.assign pf; return
    s.restore
  g.assumption

/-- Close `TablesGrow X A` along the anchors' chain: `X` is `A`, or some hypothesis `OnAnchor P A` and `TablesGrow X P`. -/
partial def closeGrow (g : MVarId) (depth : Nat) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let X := ty.appFn!.appArg!
  let A := ty.appArg!
  if ← isDefEq X A then
    g.assign (← mkAppM ``TablesGrow.refl #[X]); return
  if depth == 0 then throwError "close_grow: no chain"
  for h in ← anchorHyps do
    let hty ← instantiateMVars (← inferType h)
    let P := hty.appFn!.appArg!
    let Q := hty.appArg!
    let s ← saveState
    if (← isDefEq Q A) && !(← isDefEq P Q) then
      let g' ← mkFreshExprMVar (← mkAppM ``Steps.TablesGrow #[X, P])
      try
        closeGrow g'.mvarId! (depth - 1)
        g.assign (← mkAppM ``Steps.TablesGrow.trans #[g', ← mkAppM ``And.left #[h]])
        return
      catch _ => s.restore
    else s.restore
  throwError "close_grow: no chain"

/-- One step of the closure on the main goal. Throws if no rule applies. -/
def keepsStep (ih? : Option Name) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  if t.isForall then
    -- `∀ a ∈ l, P a` over a list written out or mapped: one goal per element
    if let .forallE _ _ (.forallE _ (hyp : Expr) _ _) _ := t then
      let hyp := hyp.consumeMData
      if hyp.isAppOfArity ``Membership.mem 5 then
        let l := (hyp.getArg! 3).consumeMData
        let tac ← match l.getAppFn.constName? with
          | some ``List.cons => some <$> `(tactic| rw [List.forall_mem_cons])
          | some ``List.nil => some <$> `(tactic| exact List.forall_mem_nil _)
          | some ``List.map => some <$> `(tactic| rw [List.forall_mem_map])
          | _ => pure none
        if let some tac := tac then
          evalTactic tac
          return
    evalTactic (← `(tactic| intro))
    return
  if t.isLet then
    evalTactic (← `(tactic| intro))
    return
  match t.getAppFn.constName? with
  | some ``OnAnchor => closeAnchor g; replaceMainGoal []
  | some ``TabOk => closeTabOk g; replaceMainGoal []
  | some ``And => evalTactic (← `(tactic| constructor))
  -- the one leaf side condition (`substEnv … true`: the value substituted is not a sort), at a caller
  | some ``Ne => evalTactic (← `(tactic| intro; first | contradiction | (simp_all; done)))
  | some ``False => evalTactic (← `(tactic| first | contradiction | (simp_all; done)))
  -- what `mapState`'s function returns at a sort: `substV` of a value that is not a sort, `renormV`
  | some ``RetK =>
    -- the lemmas are declared after this file (`Keeps/MachineLeaves.lean`): named without hygiene
    let atSort := mkIdent `Ochr.Meaning.Steps.Machine.RetK.at_sort
    let substS := mkIdent `Ochr.Meaning.Steps.Machine.retK_substV_sort
    let renormS := mkIdent `Ochr.Meaning.Steps.Machine.retK_renormV_sort
    evalTactic (← `(tactic| first | contradiction |
      (apply $atSort; intro; first | (apply $substS; simp_all; done) | apply $renormS)))
  -- merge2 (D187): an arm built from `arms.zipIdx` (`splitArmsThenClose`) is in `arms`
  | some ``Membership.mem => evalTactic (← `(tactic| first | assumption | exact List.fst_mem_of_mem_zipIdx ‹_›))
  | some ``Steps.TablesGrow =>
    (do closeGrow g 8; replaceMainGoal []) <|>
      evalTactic (← `(tactic| exact tablesGrow_of_eq rfl rfl rfl rfl rfl))
  | some ``KeepsIn =>
    let x := t.appArg!.consumeMData
    if x.isLet || x.isHeadBetaTarget || x.isMData then
      evalTactic (← `(tactic| dsimp only))
      return
    if x.getAppFn.isFVar then
      -- a computation given as a hypothesis (a continuation, a run passed in)
      evalTactic (← `(tactic| first | assumption | (apply_keeps_hyp)))
      return
    let some f := x.getAppFn.constName? | throwError "keeps_step: no constant head in {x}"
    if (← getMatcherInfo? f).isSome then
      -- a match on a constructor (the fuel's `n + 1`) reduces; any other is split
      match ← reduceMatcher? x with
      | .reduced x' =>
        let g' ← g.replaceTargetDefEq (mkApp t.appFn! x')
        replaceMainGoal [g']
      | _ =>
        evalTactic (← `(tactic| split))
        let gs ← getGoals
        setGoals (← gs.filterMapM fun g => fuelCleanup g)
      return
    -- a bind whose computation returns a computation: the induction hypothesis's `fRet` field
    -- says what the returned computation does (`keepsIn_bind_ret`)
    if f == ``Bind.bind then
      if let some ih := ih? then
        let args := x.getAppArgs
        if args.size == 6 then
          if let some f0 := args[4]!.getAppFn.constName? then
            let ihDecl ← getLocalDeclFromUserName ih
            let ihTy ← whnfR (← instantiateMVars ihDecl.type)
            if let some S := ihTy.getAppFn.constName? then
              let fld := Name.mkSimple (f0.componentsRev.head!.toString ++ "Ret")
              if isStructure (← getEnv) S && (getStructureFields (← getEnv) S).contains fld then
                let proj := mkIdent (ih ++ fld)
                let gs ← g.apply (← mkConstWithFreshMVarLevels `Ochr.Meaning.Steps.Machine.keepsIn_bind_ret)
                let mut out := #[]
                for g' in gs do
                  let ty ← instantiateMVars (← g'.getType)
                  if ty.getAppFn.constName? == some `Ochr.Meaning.Steps.Machine.RetK then
                    setGoals [g']
                    evalTactic (← `(tactic| apply $proj))
                    out := out ++ (← getGoals)
                  else out := out.push g'
                setGoals (← out.toList.filterM fun g' => do pure !(← g'.isAssigned))
                return
    -- the induction hypothesis's field named after `f`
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
    for lem in keepsLemmas (← getEnv) f do
      let ok ← (do
        let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal gs; pure true) <|> pure false
      if ok then return
    -- a local hypothesis (an induction hypothesis stated as a `∀`)
    let ok ← (do replaceMainGoal (← applyKeepsHyp g); pure true) <|> pure false
    if ok then return
    -- a projection of a computation still under a `match` (an arm of a list of pairs)
    if (← getProjectionFnInfo? f).isSome then
      let ok ← (do evalTactic (← `(tactic| first | dsimp only | split)); pure true) <|> pure false
      if ok then return
    -- an excluded case
    let ok ← (do growsAbsurd g; replaceMainGoal []; pure true) <|> pure false
    if ok then return
    throwError "keeps_step: no rule for {f}"
  | _ => throwError "keeps_step: not a closure goal"

/-- The closure to the end: every goal is walked until no rule applies. -/
partial def keepsGo (ih? : Option Name) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    let ok ← (do keepsStep ih?; pure true) <|> pure false
    if ok then
      keepsGo ih?
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

elab "keeps_go" : tactic => keepsGo none
elab "keeps_go" ppSpace colGt ih:ident : tactic => keepsGo (some ih.getId)

/-- The heads of the computations of the open goals (to see what is missing). -/
elab "keeps_heads" : tactic => do
  for g in ← getGoals do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    if t.getAppFn.constName? == some ``KeepsIn then
      let x := t.appArg!
      logInfo m!"open: {x.getAppFn}"
    else logInfo m!"open: {t}"

end Ochr.Meaning.Steps.Machine
