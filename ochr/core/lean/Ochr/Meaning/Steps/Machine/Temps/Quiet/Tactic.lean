import Ochr.Meaning.Steps.Machine.Temps.Quiet.Attr
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Core
import Ochr.Meaning.Steps.Machine.Tactic

/-!
# `qin_go`: the closure of `QIn`, by the head of the computation (mc8)

`keeps_go`'s walk (`Keeps/Tactic.lean`) for `QIn s₀ F P F' P' x`: at each goal the head constant of the computation
picks the `@[quiet]` lemmas registered for it, or the field of the induction hypothesis named after it. A bind's middle
anchor is fixed by the callee's lemma (its exit profile); `pure` closes by an equation of profiles (`prof_close`); a
take's side condition (`PLe F …`) by `ple_close` from `PLe F P` in context; a write that keeps Ω and the records keeps
the anchor (`QAnc.of_eqs` with `rfl`s); a restore needs the anchor recorded where the saved state was read.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Lean Meta Elab Tactic

attribute [quiet] qin_bind
attribute [quiet] qin_err_bind qin_exhausted_bind qin_throw_bind qin_stuckNow_bind qin_stuckOn_bind
attribute [quiet] qin_get_bind
attribute [quiet] qin_enterWorld_bind
attribute [quiet] qin_get_restore
attribute [quiet] qin_ite_pure_bind
attribute [quiet] qin_pure_eq qin_err qin_exhausted qin_throw qin_stuckNow qin_stuckOn
attribute [quiet] qin_ite qin_dite qin_map qin_discard qin_get
attribute [quiet] qin_forIn_range qin_forIn_array qin_forIn_list
attribute [quiet] qin_forIn_list_mem
attribute [quiet] qin_mapM_list qin_mapM_array qin_anyM_list qin_allM_list qin_foldlM_list
attribute [quiet] qin_mapM_list_mem qin_mapM_option
attribute [quiet] qin_tryCatch qin_tryCatchThe qin_onFail qin_catchStuck qin_locateErrors
attribute [quiet] qin_tick qin_modifyThe_log qin_getThe_fuel
attribute [quiet] qin_withLive qin_withErased qin_withErasedIf qin_withRuntime qin_withCopying
attribute [quiet] qin_restoreKeep qin_restoreNames qin_exitWorld qin_inWorld qin_privately qin_inStatement
attribute [quiet] qin_freshLoan qin_freshAbs qin_underCheck
attribute [quiet] qin_modify qin_set

/-- A loop body that always goes on (`ForInStep.yield`), whatever it runs before. -/
macro "retk_yield" : tactic => `(tactic| repeat (first | (apply RetK.bind'; intro) | exact RetK.pure' ⟨_, rfl⟩ | exact RetK.err' | exact RetK.exhausted' | (apply RetK.ite') | split))

/-- The profile lemmas `prof_close` and `ple_close` rewrite with. -/
macro "prof_simp" : tactic => `(tactic| simp only [subTop_bumpTop, subTop_succ_bumpTop, bumpTop_zero, subTop_zero,
  subAt_bumpAt, dropLast_subAt_concat, List.dropLast_concat, Nat.add_zero, Nat.zero_add] at *)

/-- A profile reached against the one promised. -/
macro "prof_close" : tactic => `(tactic| first | rfl | (split <;> rfl) | (prof_simp; done) | (prof_simp; rfl) | (prof_simp; omega) | simp_all)

/-- A floor within a profile, from `PLe F P` in context. -/
macro "ple_close" : tactic => `(tactic| first | assumption | exact PLe.nil _ | (apply ple_subAt_concat; assumption) | exact PLe.bumpTop ‹_› _ | exact PLe.concat ‹_› _ | (prof_simp; first | assumption | exact PLe.bumpTop ‹_› _ | exact PLe.concat ‹_› _) | (simp only [subTop_bumpTop, subTop_succ_bumpTop, *]; done))

/-- The `KeepsIn` conclusions a proof `e : T` gives: `T`'s binders and `have`s opened into
metavariables, and a conjunction split into its two sides. -/
partial def qinConcls (e : Expr) : MetaM (List (Expr × Array Expr × Expr)) := do
  let (mvs, c) ← openHyp (← instantiateMVars (← inferType e))
  let pf := mkAppN e mvs
  if c.isAppOfArity ``And 2 then
    let l ← qinConcls (← mkAppM ``And.left #[pf])
    let r ← qinConcls (← mkAppM ``And.right #[pf])
    return (l ++ r).map fun (p, ms, c) => (p, mvs ++ ms, c)
  if c.getAppFn.constName? == some ``QIn then return [(pf, mvs, c)]
  return []

/-- Apply the first local hypothesis (or one side of a conjunction) whose conclusion is a
`KeepsIn` and that applies (its binders, `have`s included, opened at reducible transparency). -/
def applyQinHyp (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let st ← saveState
    let cs ← (qinConcls d.toExpr) <|> pure []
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
  throwError "apply_tin_hyp: no hypothesis applies"

elab "apply_tin_hyp" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← applyQinHyp g)

/-- The local hypotheses `QAnc _ _ _ _`. -/
def qancHyps : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.consumeMData.isAppOfArity ``QAnc 4 then out := out.push d.toExpr
  return out

/-- Assign each `QAnc` goal of `gs` a hypothesis (backtracking), then close the rest by `rfl`. -/
partial def fillQAnc (hs : Array Expr) : List MVarId → MetaM Unit
  | [] => pure ()
  | g :: gs => do
    if ← g.isAssigned then return ← fillQAnc hs gs
    let t ← instantiateMVars (← g.getType)
    if t.isAppOfArity ``QAnc 4 then
      for h in hs do
        let s ← saveState
        try
          unless ← isDefEq (mkMVar g) h do throwError "no"
          fillQAnc hs gs; return
        catch _ => s.restore
      throwError "fillQAnc: no hypothesis"
    else
      g.refl; fillQAnc hs gs

/-- Close `QAnc s₀ F' P' X` from hypotheses `QAnc s₀ F P Z`: `X` has `Z`'s Ω and records (`QAnc.of_eqs`), or a cleared
Ω (`QAnc.clear`), or one hypothesis's Ω and another's records (`QAnc.of_env`). -/
def closeQAnc (g : MVarId) : MetaM Unit := g.withContext do
  let hs ← qancHyps
  for lem in [``QAnc.of_eqs, ``QAnc.clear, ``QAnc.of_env] do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
      -- the `QAnc` goals first, so that the equations are checked with the hypotheses' states
      let (an, rest) ← gs.partitionM fun g' => do pure ((← instantiateMVars (← g'.getType)).isAppOfArity ``QAnc 4)
      fillQAnc hs (an ++ rest)
      return
    catch _ => s.restore
  throwError "close_anc: no hypothesis gives {← g.getType}"

/-- One step of the closure on the main goal. Throws if no rule applies. -/
def qinStep (ih? : Option Name) (extra : List Name := []) : TacticM Unit := do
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
  | some ``QAnc => closeQAnc g; replaceMainGoal []
  | some ``And => evalTactic (← `(tactic| constructor))
  -- the floor within a profile (a take's side condition, from `PLe F P` in context)
  | some ``PLe => evalTactic (← `(tactic| ple_close))
  -- a profile reached against the one promised (`qin_pure_eq`)
  | some ``Eq => evalTactic (← `(tactic| prof_close))
  -- `substEnv`'s side condition: the target is a loan, or the value substituted holds no loan and no mark
  | some ``Or => evalTactic (← `(tactic| first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr rfl | (right; assumption) | (simp_all; done)))
  -- merge2 (D187): an arm built from `arms.zipIdx` (`splitArmsThenClose`) is in `arms`
  | some ``Membership.mem => evalTactic (← `(tactic| first | assumption | exact List.fst_mem_of_mem_zipIdx ‹_›))
  -- the quiet lend's side condition (`qin_lendEnv`: not `.into`) and the quiet fill's (`substEnv` at a loan)
  | some ``Ne => evalTactic (← `(tactic| (intro h; cases h)))
  | some ``Not => evalTactic (← `(tactic| (intro h; cases h)))
  | some ``Exists => evalTactic (← `(tactic| first | exact ⟨_, rfl⟩ | assumption))
  -- a body's start, recorded where it was read (`qin_start_bind`)
  | some ``QAncEnv => evalTactic (← `(tactic| first | assumption | (injections; done) | (injections; subst_vars; apply QAncEnv.of_anc; assumption) | solve_by_elim))
  -- a write above the floor: the position below it is excluded
  | some ``KE => evalTactic (← `(tactic| first | (exfalso; omega) | (injections; subst_vars; exfalso; omega)))
  -- a loop body that always goes on (`retk_yield`)
  | some ``RetK => evalTactic (← `(tactic| (retk_yield; done)))
  -- what `mapState`'s function returns from an anchor's state: its argument kept or ended (`KE`): a fill (`substV` at
  -- a loan) or a lend other than `.into`
  | some ``RetKR =>
    let s1 := mkIdent `Ochr.Meaning.Steps.Machine.Quiet.retK_substV_ke
    let s3 := mkIdent `Ochr.Meaning.Steps.Machine.Quiet.retK_lendV_ke
    evalTactic (← `(tactic| first | exact $s1 ‹_› | (exact $s3 (by simp))))
  | some ``QIn =>
    let x := t.appArg!.consumeMData
    if x.isLet || x.isHeadBetaTarget || x.isMData then
      evalTactic (← `(tactic| dsimp only))
      return
    if x.getAppFn.isFVar then
      -- a computation given as a hypothesis (a continuation, a run passed in)
      evalTactic (← `(tactic| first | assumption | (apply_tin_hyp)))
      return
    let some f := x.getAppFn.constName? | throwError "qin_step: no constant head in {x}"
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
                let gs ← g.apply (← mkConstWithFreshMVarLevels `Ochr.Meaning.Steps.Machine.Quiet.qin_bind_ret)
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
            evalTactic (← `(tactic| first | apply $proj | (apply QIn.post_eq; apply $proj)))
            return
    -- the lemmas the caller puts first (`qin_go ih with …`: a loop whose iterations each push one)
    for lem in extra do
      let ok ← (do
        let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal gs; pure true) <|> pure false
      if ok then return
    for lem in quietLemmas (← getEnv) f do
      let ok ← (do
        let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal gs; pure true) <|> pure false
      if ok then return
    -- a leaf that moves the profile in tail position: its exit anchor, then an equation with the promised one
    for lem in quietLemmas (← getEnv) f do
      let s ← saveState
      let ok ← (do
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``QIn.post_eq)
        let some h := gs.head? | throwError "post_eq"
        let hs ← withReducible <| h.apply (← mkConstWithFreshMVarLevels lem)
        replaceMainGoal (hs ++ gs.tail); pure true) <|> pure false
      if ok then return
      s.restore
    -- a local hypothesis (an induction hypothesis stated as a `∀`)
    let ok ← (do replaceMainGoal (← applyQinHyp g); pure true) <|> pure false
    if ok then return
    -- a projection of a computation still under a `match` (an arm of a list of pairs)
    if (← getProjectionFnInfo? f).isSome then
      let ok ← (do evalTactic (← `(tactic| first | dsimp only | split)); pure true) <|> pure false
      if ok then return
    -- an excluded case
    let ok ← (do growsAbsurd g; replaceMainGoal []; pure true) <|> pure false
    if ok then return
    throwError "qin_step: no rule for {f}"
  | _ => throwError "qin_step: not a closure goal"

/-- The closure to the end: every goal is walked until no rule applies. -/
partial def qinGo (ih? : Option Name) (extra : List Name := []) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    let ok ← (do qinStep ih? extra; pure true) <|> pure false
    if ok then
      qinGo ih? extra
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

/-- The walk of a run that ends by restoring a recorded state (`QFrom`): skip every bind to the restore; a restore
followed by more (`restoreKeep saved; …`, `nfSealed`; `restoreNames saved; pure r`, `conv`) hands its continuation
back as a `QIn` goal at the restored anchor (`qfrom_bind_tin`). -/
partial def qfromGo : TacticM Unit := do
  let mut out : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    let t ← instantiateMVars (← g.getType)
    unless t.consumeMData.isAppOfArity ``QFrom 5 do
      out := out.push g; continue
    let ok ← (do evalTactic (← `(tactic| first
      | (apply qfrom_restoreKeep; assumption)
      | (apply qfrom_restoreNames; assumption)
      | (apply qfrom_exitWorld; assumption)
      | (apply qfrom_bind_tin; (first | (apply qfrom_restoreKeep; assumption) | (apply qfrom_restoreNames; assumption) | (apply qfrom_exitWorld; assumption)))
      | (apply qfrom_bind; intro)
      | apply qfrom_ite
      | exact qfrom_err _ | exact qfrom_exhausted _ | exact qfrom_throw _
      | split
      | (dsimp only))); pure true) <|> pure false
    if ok then
      qfromGo
      out := out ++ (← getGoals)
    else out := out.push g
  setGoals out.toList

elab "qfrom_go" : tactic => qfromGo

/-- `qin_go`, but at a read of the state first try: the rest restores it (`qin_get_bind_from`, the `QFrom` walk). -/
partial def qinGoRestore (ih : Name) (debug : Bool := false) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    let s ← saveState
    let t ← instantiateMVars (← g.getType)
    let isGetBind := t.consumeMData.isAppOfArity ``QIn 7 &&
      (let x := t.consumeMData.appArg!.consumeMData
       x.isAppOfArity ``Bind.bind 6 && (x.getArg! 4).consumeMData.isAppOfArity ``MonadState.get 3 ||
       x.isAppOfArity ``Bind.bind 6 && (x.getArg! 4).consumeMData.isAppOfArity ``MonadStateOf.get 3)
    if isGetBind && debug then
      evalTactic (← `(tactic| apply qin_get_bind_from; intro _ _))
      qfromGo
      out := out ++ (← getGoals)
      continue
    if isGetBind then
      let ok ← (do
        evalTactic (← `(tactic| apply qin_get_bind_from; intro _ _))
        qfromGo
        -- the continuations after a restore, walked as usual
        qinGoRestore ih debug
        unless (← getGoals).isEmpty do throwError "qfrom: goals left"
        pure true) <|> (do s.restore; pure false)
      if ok then continue
    let ok ← (do qinStep (some ih); pure true) <|> pure false
    if ok then
      qinGoRestore ih debug
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

elab "qin_go!" ppSpace colGt ih:ident : tactic => qinGoRestore ih.getId
elab "qin_go!?" ppSpace colGt ih:ident : tactic => qinGoRestore ih.getId true

elab "qin_go" : tactic => qinGo none
elab "qin_go" ppSpace colGt ih:ident : tactic => qinGo (some ih.getId)
elab "qin_go" ppSpace colGt ih:ident " with" ls:(ppSpace colGt ident)+ : tactic => do
  let ns ← ls.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
  qinGo (some ih.getId) ns.toList

/-- The heads of the computations of the open goals (to see what is missing). -/
elab "qin_heads" : tactic => do
  for g in ← getGoals do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    if t.getAppFn.constName? == some ``QIn then
      let x := t.appArg!
      logInfo m!"open: {x.getAppFn}"
    else logInfo m!"open: {t}"

end Ochr.Meaning.Steps.Machine.Quiet
