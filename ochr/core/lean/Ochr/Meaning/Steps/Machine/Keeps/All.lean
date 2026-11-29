import Ochr.Meaning.Steps.Machine.Keeps.Zero
import Ochr.Meaning.Steps.Machine.Keeps.StepSubst
import Ochr.Meaning.Steps.Machine.Keeps.StepBorrow
import Ochr.Meaning.Steps.Machine.Keeps.StepPlace
import Ochr.Meaning.Steps.Machine.Keeps.StepTypes
import Ochr.Meaning.Steps.Machine.Keeps.StepEval
import Ochr.Meaning.Steps.Machine.Keeps.StepCall
import Ochr.Meaning.Steps.Machine.Keeps.StepMatch
import Ochr.Meaning.Steps.Machine.Keeps.StepJoin
import Ochr.Meaning.Steps.Machine.Keeps.StepTail
import Ochr.Meaning.Steps.Machine.Keeps.StepConv

/-!
# Every function of the machine's block keeps the tables' shape, assembled (lead53, docs/31 D308)

`machineKeeps nf`: every function of `Machine.lean`'s mutual block, at every fuel, keeps the tables' shape (`TabOk`, which
is `Master.TabInv`) on every successful run from a state that grew from the anchor and has it, at every anchor and
argument (`substEnv` with `types`, `generalizeNeutral` and `generalizeFound` of a value that is not a sort, the one leaf
side condition, which each caller's own match shows). The base is `Keeps/Zero.lean`; the step at `nf + 1` from the
hypothesis at `nf` is `Keeps/Step*.lean`, one lemma per function, generated from `machineGrows`' (`Machine/All.lean`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- What `joinCont` returns keeps the shape too: `k` itself, or `k` after the drops of the join. -/
theorem retK_joinCont (nf : Nat) (ih : MachineKeeps nf) (mt : Term) (k : Value → Value → M Unit)
    (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)) :
    RetK (Ochr.joinCont (nf + 1) mt k) (fun k' => ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k' r R)) := by
  unfold Ochr.joinCont
  dsimp only
  refine RetK.bind' fun a => ?_
  split
  · exact RetK.pure' hk
  · exact RetK.pure' fun r R S₀ => by keeps_go ih

theorem retK_joinCont_zero (mt : Term) (k : Value → Value → M Unit) (_ : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)) :
    RetK (Ochr.joinCont 0 mt k) (fun k' => ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k' r R)) := by
  constructor
  intro s f l a s' f' l' h
  cases h

theorem machineKeeps_zero : MachineKeeps 0 where
  substV := kzero_substV
  substT := kzero_substT
  substEnv := kzero_substEnv
  nfSealed := kzero_nfSealed
  endBorrow := kzero_endBorrow
  lentUnknown := kzero_lentUnknown
  repackCheck := kzero_repackCheck
  repackAt := kzero_repackAt
  bodyReturns := kzero_bodyReturns
  endAll := kzero_endAll
  obsResult := kzero_obsResult
  endTopLoan := kzero_endTopLoan
  accessPath := kzero_accessPath
  accessInside := kzero_accessInside
  openWrite := kzero_openWrite
  accessNeutralHead := kzero_accessNeutralHead
  readPlace := kzero_readPlace
  copyRead := kzero_copyRead
  borrowPlace := kzero_borrowPlace
  assignPlace := kzero_assignPlace
  dropTopBind := kzero_dropTopBind
  endLoansOfTopBind := kzero_endLoansOfTopBind
  dropValue := kzero_dropValue
  endLoansOfTopTemp := kzero_endLoansOfTopTemp
  popFrame := kzero_popFrame
  popBody := kzero_popBody
  placeType? := kzero_placeTypeQ
  placeType := kzero_placeType
  natPlace := kzero_natPlace
  projIn := kzero_projIn
  projMatch := kzero_projMatch
  projStep := kzero_projStep
  depFieldType := kzero_depFieldType
  fieldDeclType := kzero_fieldDeclType
  packedErr := kzero_packedErr
  convVal := kzero_convVal
  valType? := kzero_valTypeQ
  valType := kzero_valType
  sealedType? := kzero_sealedTypeQ
  fieldTele := kzero_fieldTele
  fieldTypes := kzero_fieldTypes
  fieldTypesOf := kzero_fieldTypesOf
  fieldsGeneric := kzero_fieldsGeneric
  fieldTypeAt := kzero_fieldTypeAt
  indValType? := kzero_indValTypeQ
  bindDataFields := kzero_bindDataFields
  piSort := kzero_piSort
  evalType := kzero_evalType
  capture := kzero_capture
  conv := kzero_conv
  convList := kzero_convList
  convTList := kzero_convTList
  convPi := kzero_convPi
  convT := kzero_convT
  convFn := kzero_convFn
  convFnRun := kzero_convFnRun
  mkEqM := kzero_mkEqM
  rewriteGoal := kzero_rewriteGoal
  expectTy := kzero_expectTy
  eval := kzero_eval
  evalAt := kzero_evalAt
  jMotiveAt := kzero_jMotiveAt
  evalCore := kzero_evalCore
  unknownLent := kzero_unknownLent
  lentProofAssign := kzero_lentProofAssign
  lentLeafCheck := kzero_lentLeafCheck
  evalTInd := kzero_evalTInd
  evalParams := kzero_evalParams
  checkParams := kzero_checkParams
  evalCtor := kzero_evalCtor
  stmtCallee := kzero_stmtCallee
  evalCall := kzero_evalCall
  argHint := kzero_argHint
  funType? := kzero_funTypeQ
  funType := kzero_funType
  callType := kzero_callType
  declCallType := kzero_declCallType
  forceHint := kzero_forceHint
  paramTypes := kzero_paramTypes
  bindTy? := kzero_bindTyQ
  endBorrowArgs := kzero_endBorrowArgs
  runBody := kzero_runBody
  runBodyCore := kzero_runBodyCore
  callFn := kzero_callFn
  closeCall := kzero_closeCall
  refine := kzero_refine
  evalMatch := kzero_evalMatch
  natScrutinee := kzero_natScrutinee
  generalizeNeutral := kzero_generalizeNeutral
  sealedResultType? := kzero_sealedResultTypeQ
  renormAll := kzero_renormAll
  renormV := kzero_renormV
  renormT := kzero_renormT
  splitThenClose := kzero_splitThenClose
  splitArmsThenClose := kzero_splitArmsThenClose
  ctorRefinement := kzero_ctorRefinement
  scrutType := kzero_scrutType
  evalMatchByType := kzero_evalMatchByType
  evalMatchInd := kzero_evalMatchInd
  etaInPlace := kzero_etaInPlace
  etaPlace := kzero_etaPlace
  movedPlace := kzero_movedPlace
  staticJoin := kzero_staticJoin
  joinDrop := kzero_joinDrop
  joinCont := kzero_joinCont
  joinEnds := kzero_joinEnds
  blockEntry := kzero_blockEntry
  entryAccess := kzero_entryAccess
  dropAtJoin := kzero_dropAtJoin
  blockCaptures := kzero_blockCaptures
  closeBlock := kzero_closeBlock
  observe := kzero_observe
  idType := kzero_idType
  stuckScrutinee := kzero_stuckScrutinee
  findSplit := kzero_findSplit
  generalizeFound := kzero_generalizeFound
  splitTarget := kzero_splitTarget
  checkTail := kzero_checkTail
  checkTailAt := kzero_checkTailAt
  checkFix := kzero_checkFix
  joinContRet := retK_joinCont_zero

theorem machineKeeps_succ (nf : Nat) (ih : MachineKeeps nf) : MachineKeeps (nf + 1) where
  substV := kstep_substV ih
  substT := kstep_substT ih
  substEnv := kstep_substEnv ih
  nfSealed := kstep_nfSealed ih
  endBorrow := kstep_endBorrow ih
  lentUnknown := kstep_lentUnknown ih
  repackCheck := kstep_repackCheck ih
  repackAt := kstep_repackAt ih
  bodyReturns := kstep_bodyReturns ih
  endAll := kstep_endAll ih
  obsResult := kstep_obsResult ih
  endTopLoan := kstep_endTopLoan ih
  accessPath := kstep_accessPath ih
  accessInside := kstep_accessInside ih
  openWrite := kstep_openWrite ih
  accessNeutralHead := kstep_accessNeutralHead ih
  readPlace := kstep_readPlace ih
  copyRead := kstep_copyRead ih
  borrowPlace := kstep_borrowPlace ih
  assignPlace := kstep_assignPlace ih
  dropTopBind := kstep_dropTopBind ih
  endLoansOfTopBind := kstep_endLoansOfTopBind ih
  dropValue := kstep_dropValue ih
  endLoansOfTopTemp := kstep_endLoansOfTopTemp ih
  popFrame := kstep_popFrame ih
  popBody := kstep_popBody ih
  placeType? := kstep_placeTypeQ ih
  placeType := kstep_placeType ih
  natPlace := kstep_natPlace ih
  projIn := kstep_projIn ih
  projMatch := kstep_projMatch ih
  projStep := kstep_projStep ih
  depFieldType := kstep_depFieldType ih
  fieldDeclType := kstep_fieldDeclType ih
  packedErr := kstep_packedErr ih
  convVal := kstep_convVal ih
  valType? := kstep_valTypeQ ih
  valType := kstep_valType ih
  sealedType? := kstep_sealedTypeQ ih
  fieldTele := kstep_fieldTele ih
  fieldTypes := kstep_fieldTypes ih
  fieldTypesOf := kstep_fieldTypesOf ih
  fieldsGeneric := kstep_fieldsGeneric ih
  fieldTypeAt := kstep_fieldTypeAt ih
  indValType? := kstep_indValTypeQ ih
  bindDataFields := kstep_bindDataFields ih
  piSort := kstep_piSort ih
  evalType := kstep_evalType ih
  capture := kstep_capture ih
  conv := kstep_conv ih
  convList := kstep_convList ih
  convTList := kstep_convTList ih
  convPi := kstep_convPi ih
  convT := kstep_convT ih
  convFn := kstep_convFn ih
  convFnRun := kstep_convFnRun ih
  mkEqM := kstep_mkEqM ih
  rewriteGoal := kstep_rewriteGoal ih
  expectTy := kstep_expectTy ih
  eval := kstep_eval ih
  evalAt := kstep_evalAt ih
  jMotiveAt := kstep_jMotiveAt ih
  evalCore := kstep_evalCore ih
  unknownLent := kstep_unknownLent ih
  lentProofAssign := kstep_lentProofAssign ih
  lentLeafCheck := kstep_lentLeafCheck ih
  evalTInd := kstep_evalTInd ih
  evalParams := kstep_evalParams ih
  checkParams := kstep_checkParams ih
  evalCtor := kstep_evalCtor ih
  stmtCallee := kstep_stmtCallee ih
  evalCall := kstep_evalCall ih
  argHint := kstep_argHint ih
  funType? := kstep_funTypeQ ih
  funType := kstep_funType ih
  callType := kstep_callType ih
  declCallType := kstep_declCallType ih
  forceHint := kstep_forceHint ih
  paramTypes := kstep_paramTypes ih
  bindTy? := kstep_bindTyQ ih
  endBorrowArgs := kstep_endBorrowArgs ih
  runBody := kstep_runBody ih
  runBodyCore := kstep_runBodyCore ih
  callFn := kstep_callFn ih
  closeCall := kstep_closeCall ih
  refine := kstep_refine ih
  evalMatch := kstep_evalMatch ih
  natScrutinee := kstep_natScrutinee ih
  generalizeNeutral := kstep_generalizeNeutral ih
  sealedResultType? := kstep_sealedResultTypeQ ih
  renormAll := kstep_renormAll ih
  renormV := kstep_renormV ih
  renormT := kstep_renormT ih
  splitThenClose := kstep_splitThenClose ih
  splitArmsThenClose := kstep_splitArmsThenClose ih
  ctorRefinement := kstep_ctorRefinement ih
  scrutType := kstep_scrutType ih
  evalMatchByType := kstep_evalMatchByType ih
  evalMatchInd := kstep_evalMatchInd ih
  etaInPlace := kstep_etaInPlace ih
  etaPlace := kstep_etaPlace ih
  movedPlace := kstep_movedPlace ih
  staticJoin := kstep_staticJoin ih
  joinDrop := kstep_joinDrop ih
  joinCont := kstep_joinCont ih
  joinEnds := kstep_joinEnds ih
  blockEntry := kstep_blockEntry ih
  entryAccess := kstep_entryAccess ih
  dropAtJoin := kstep_dropAtJoin ih
  blockCaptures := kstep_blockCaptures ih
  closeBlock := kstep_closeBlock ih
  observe := kstep_observe ih
  idType := kstep_idType ih
  stuckScrutinee := kstep_stuckScrutinee ih
  findSplit := kstep_findSplit ih
  generalizeFound := kstep_generalizeFound ih
  splitTarget := kstep_splitTarget ih
  checkTail := kstep_checkTail ih
  checkTailAt := kstep_checkTailAt ih
  checkFix := kstep_checkFix ih
  joinContRet := retK_joinCont nf ih

/-- **Every function of the machine's mutual block keeps the tables' shape**, at every fuel, anchor and argument. -/
theorem machineKeeps : ∀ nf, MachineKeeps nf
  | 0 => machineKeeps_zero
  | nf + 1 => machineKeeps_succ nf (machineKeeps nf)

end Ochr.Meaning.Steps.Machine
