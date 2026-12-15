import Ochr.Meaning.Steps.Machine.Keeps.MachineLeaves
import Ochr.Meaning.Steps.Machine.All

/-!
# The induction hypothesis over the machine's mutual block, for the tables' shape (lead53, docs/31 D308)

`Machine/IH.lean`'s `MachineGrows` with `KeepsIn` for `GrowsIn` (generated from it): `MachineKeeps nf` says every
function of the block at fuel `nf` keeps the tables' shape (`TabOk`) at every anchor. The anchor is named `S₀` here
(some functions have a parameter `A`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

@[keeps] theorem keepsIn_joinLogged {A : MState} (st : List Place) : KeepsIn A (joinLogged st) := by
  unfold joinLogged; keeps_go

@[keeps] theorem keepsIn_lentInFields {A : MState} (q : Place) (g : FieldRef) : KeepsIn A (lentInFields q g) := by
  unfold lentInFields; keeps_go

@[keeps] theorem keepsIn_ctorArms {A : MState} (d : IndDecl) (p : Place) (arms : List (Hint × Term)) :
    KeepsIn A (ctorArms d p arms) := by
  unfold ctorArms; keeps_go

/-- **Every function of the machine's mutual block at fuel `nf` keeps the tables' shape**, from a state that grew from
the anchor and has it (`KeepsIn`), at every anchor and every argument; a function taking a computation assumes it of the
computation; `substEnv` with `types` (and `generalizeNeutral`, `generalizeFound`, which call it) of a value that is not a
sort. -/
structure MachineKeeps (nf : Nat) : Prop where
  substV : ∀ (x : Value) (r : Value) (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substV nf x r v)
  substT : ∀ (x : Value) (r : Value) (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substT nf x r t)
  substEnv : ∀ (x : Value) (r : Value) (types : Bool) (hx : types = true → ∀ l, x ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substEnv nf x r types)
  nfSealed : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.nfSealed nf t)
  endBorrow : ∀ (l : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrow nf l)
  lentUnknown : ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentUnknown nf v)
  repackCheck : ∀ (what : String) (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackCheck nf what v T)
  repackAt : ∀ (p : Place) (T : Value) (what : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackAt nf p T what)
  bodyReturns : ∀ (what : String) (v : Value) (T : Value) (lent : List Place) (lentWhat : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bodyReturns nf what v T lent lentWhat)
  endAll : ∀ S₀ : MState, KeepsIn S₀ (Ochr.endAll nf)
  obsResult : ∀ (r : Value) (T : Option Value) (σw? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.obsResult nf r T σw?)
  endTopLoan : ∀ (l : Nat) (site : String) (p? : Option Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endTopLoan nf l site p?)
  accessPath : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessPath nf p)
  accessInside : ∀ (p : Place) (owned : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessInside nf p owned)
  openWrite : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.openWrite nf p)
  accessNeutralHead : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessNeutralHead nf p)
  readPlace : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.readPlace nf p)
  copyRead : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.copyRead nf p)
  borrowPlace : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.borrowPlace nf p)
  assignPlace : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.assignPlace nf p)
  dropTopBind : ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropTopBind nf)
  endLoansOfTopBind : ∀ (f : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopBind nf f)
  dropValue : ∀ (v : Value) (T : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropValue nf v T)
  endLoansOfTopTemp : ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopTemp nf)
  popFrame : ∀ S₀ : MState, KeepsIn S₀ (Ochr.popFrame nf)
  popBody : ∀ (start : Option Env) (v : Value) (T : Option Value) (site : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.popBody nf start v T site)
  placeType? : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType? nf p)
  placeType : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType nf p)
  natPlace : ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natPlace nf q)
  projIn : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projIn nf p)
  projMatch : ∀ (q : Place) (i : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projMatch nf q i)
  projStep : ∀ (s : Place × Nat × (Place → Place)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projStep nf s)
  depFieldType : ∀ (d : IndDecl) (ps : List Value) (g : FieldRef) (q : Place) (declared : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.depFieldType nf d ps g q declared)
  fieldDeclType : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldDeclType nf p)
  packedErr : ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.packedErr nf v T)
  convVal : ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convVal nf v T)
  valType? : ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType? nf v)
  valType : ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType nf v)
  sealedType : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.sealedType nf t)
  fieldTele : ∀ (d : IndDecl) (ps : List Value) (c : Nat) (val : Nat → Value → M Value) (hval : ∀ i v, ∀ S₀ : MState, KeepsIn S₀ (val i v)) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTele nf d ps c val upto)
  fieldTypes : ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypes nf d ps c)
  fieldTypesOf : ∀ (d : IndDecl) (ps : List Value) (c : Nat) (fs : List Value) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypesOf nf d ps c fs upto)
  fieldsGeneric : ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldsGeneric nf d ps c)
  fieldTypeAt : ∀ (d : IndDecl) (sol : Array (Option Value)) (c : Nat) (i : Nat) (earlier : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypeAt nf d sol c i earlier)
  indValType? : ∀ (t : String) (c : Nat) (fs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.indValType? nf t c fs)
  bindDataFields : ∀ (p : Place) (d : IndDecl) (ps : List Value) (c : Nat) (arm : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindDataFields nf p d ps c arm)
  piSort : ∀ (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.piSort nf T)
  evalType : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalType nf t)
  capture : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.capture nf t)
  conv : ∀ (v : Value) (w : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.conv nf v w)
  convList : ∀ (as : List Value) (bs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convList nf as bs)
  convTList : ∀ (as : List Term) (bs : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convTList nf as bs)
  convPi : ∀ (P : Value) (Q : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convPi nf P Q)
  convT : ∀ (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convT nf t u)
  convFn : ∀ (f : Value) (g : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFn nf f g)
  convFnRun : ∀ (f : Value) (g : Value) (pf : Value) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFnRun nf f g pf cs hs ds c)
  mkEqM : ∀ (A : Value) (a : Value) (b : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.mkEqM nf A a b)
  rewriteGoal : ∀ (rev : Bool) (h : Term) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.rewriteGoal nf rev h G)
  expectTy : ∀ (what : String) (T : Option Value) (A : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.expectTy nf what T A)
  eval : ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.eval nf typed t hint given)
  evalAt : ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalAt nf typed t hint given)
  jMotiveAt : ∀ (A : Term) (P : Term) (av : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.jMotiveAt nf A P av)
  evalCore : ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCore nf typed t hint given)
  unknownLent : ∀ (what : String) (ls : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.unknownLent nf what ls)
  lentProofAssign : ∀ (p : Place) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentProofAssign nf p u)
  lentLeafCheck : ∀ (p : Place) (Tv : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentLeafCheck nf p Tv)
  evalTInd : ∀ (typed : Bool) (n : String) (as : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalTInd nf typed n as)
  evalParams : ∀ (n : String) (as : List Term) (typed : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalParams nf n as typed)
  checkParams : ∀ (d : IndDecl) (n : String) (vs : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkParams nf d n vs tys)
  evalCtor : ∀ (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts : List Term) (as : List Term) (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCtor nf typed ty c h pts as hint)
  stmtCallee : ∀ (fv : Value) (fT : Option Value) (cls? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stmtCallee nf fv fT cls?)
  evalCall : ∀ (typed : Bool) (f : Term) (as : List Term) (head : Bool) (cls? : Option Nat) (res? : Option DeclInfo) (given : Option (Value × List Value)) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCall nf typed f as head cls? res? given blockRun blockHint)
  argHint : ∀ (fv : Value) (fT : Option Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.argHint nf fv fT ws)
  funType? : ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType? nf fv fT)
  funType : ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType nf fv fT)
  callType : ∀ (piTy : Value) (ws : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callType nf piTy ws tys)
  declCallType : ∀ (piTy : Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.declCallType nf piTy ws)
  forceHint : ∀ (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.forceHint nf hint)
  paramTypes : ∀ (piTy : Value) (ws : List Value) (need : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.paramTypes nf piTy ws need)
  bindTy? : ∀ (pos : Pos), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindTy? nf pos)
  endBorrowArgs : ∀ (n : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrowArgs nf n)
  runBody : ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBody nf fv cs t rd ws B blockRun blockHint)
  runBodyCore : ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBodyCore nf fv cs t rd ws B self hs ds c dec body blockRun blockHint)
  callFn : ∀ (typed : Bool) (fT : Option Value) (n : Nat) (tys : Array (Option Value)) (head : Bool) (cls? : Option Nat) (recUid? : Option Nat) (res : DeclInfo) (fills : Array Bool) (want : Bool) (defer : Bool) (resTy : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callFn nf typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint)
  closeCall : ∀ (n : Nat) (kind : Kind) (res : DeclInfo) (fills : Array Bool) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeCall nf n kind res fills tys)
  refine : ∀ (σ : Nat) (r : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.refine nf σ r)
  evalMatch : ∀ (typed : Bool) (p : Place) (z : Term) (s : Term) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatch nf typed p z s expected tail)
  natScrutinee : ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natScrutinee nf p)
  generalizeNeutral : ∀ (p : Place) (n : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeNeutral nf p n)
  renormAll : ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormAll nf)
  renormV : ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormV nf v)
  renormT : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormT nf t)
  splitThenClose : ∀ (p : Place) (z : Term) (s : Term) (σ : Option Nat) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitThenClose nf p z s σ expected)
  splitArmsThenClose : ∀ (mt : Term) (σ? : Option Nat) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitArmsThenClose nf mt σ? arms expected)
  blockCall : ∀ (typed : Bool) (mt : Term) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCall nf typed mt arms expected)
  ctorRefinement : ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.ctorRefinement nf d ps c)
  scrutType : ∀ (p : Place) (ty : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.scrutType nf p ty)
  evalMatchByType : ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchByType nf typed p ty arms expected tail)
  evalMatchInd : ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchInd nf typed p ty arms expected tail)
  etaInPlace : ∀ (σ : Nat) (d : IndDecl) (ps : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaInPlace nf σ d ps)
  etaPlace : ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaPlace nf q)
  movedPlace : ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.movedPlace nf q)
  staticJoin : ∀ (mt : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.staticJoin nf mt)
  joinDrop : ∀ (mt : Term) (run : M (Value × Option Value)) (hrun : ∀ S₀ : MState, KeepsIn S₀ run), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinDrop nf mt run)
  joinCont : ∀ (mt : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinCont nf mt k)
  entryAccess : ∀ (capsS : Array (Place × Nat)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.entryAccess nf capsS)
  dropAtJoin : ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropAtJoin nf q)
  blockCaptures : ∀ (mt : Term) (armMovedAll : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCaptures nf mt armMovedAll)
  closeBlock : ∀ (mt : Term) (arms : List BlockArm) (harms : ∀ a ∈ arms, ∀ b, ∀ S₀ : MState, KeepsIn S₀ (a.setup b)) (B? : Option Value) (unchecked : Option (Bool × Option Value)) (goal? : Option (Value × (Value → Value → String))), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeBlock nf mt arms B? unchecked goal?)
  observe : ∀ (typed : Bool) (t : Term) (A : Value) (W : List Pos) (refs : List (Place × Value × Value)) (consumed : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.observe nf typed t A W refs consumed)
  idType : ∀ (typed : Bool) (A : Term) (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.idType nf typed A t u)
  stuckScrutinee : ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stuckScrutinee nf t)
  findSplit : ∀ (f : String) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.findSplit nf f G)
  generalizeFound : ∀ (n : Value) (T : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeFound nf n T)
  splitTarget : ∀ (f : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitTarget nf f)
  checkTail : ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTail nf t k)
  checkTailAt : ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTailAt nf t k)
  checkFix : ∀ (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat)) (rd : List (DeclInfo × Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkFix nf fv cs t capRec rd)
  joinContRet : ∀ (mt : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)),
    RetK (Ochr.joinCont nf mt k) (fun k' => ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k' r R))
end Ochr.Meaning.Steps.Machine
