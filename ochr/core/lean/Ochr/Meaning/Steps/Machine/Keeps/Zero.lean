import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The base of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Zero.lean`): every function at fuel `0`

Each is out of fuel at once, or (`convList`, `convTList`) answers an empty list without running.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps


theorem kzero_substV :
    ∀ (x : Value) (r : Value) (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substV 0 x r v) := by
  intro x r v
  unfold Ochr.substV; keeps_go

theorem kzero_substT :
    ∀ (x : Value) (r : Value) (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substT 0 x r t) := by
  intro x r t
  unfold Ochr.substT; keeps_go

theorem kzero_substEnv :
    ∀ (x : Value) (r : Value) (types : Bool) (hx : types = true → ∀ l, x ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substEnv 0 x r types) := by
  intro x r types hx
  unfold Ochr.substEnv; keeps_go

theorem kzero_nfSealed :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.nfSealed 0 t) := by
  intro t
  unfold Ochr.nfSealed; keeps_go

theorem kzero_endBorrow :
    ∀ (l : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrow 0 l) := by
  intro l
  unfold Ochr.endBorrow; keeps_go

theorem kzero_lentUnknown :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentUnknown 0 v) := by
  intro v
  unfold Ochr.lentUnknown; keeps_go

theorem kzero_repackCheck :
    ∀ (what : String) (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackCheck 0 what v T) := by
  intro what v T
  unfold Ochr.repackCheck; keeps_go

theorem kzero_repackAt :
    ∀ (p : Place) (T : Value) (what : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackAt 0 p T what) := by
  intro p T what
  unfold Ochr.repackAt; keeps_go

theorem kzero_bodyReturns :
    ∀ (what : String) (v : Value) (T : Value) (lent : List Place) (lentWhat : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bodyReturns 0 what v T lent lentWhat) := by
  intro what v T lent lentWhat
  unfold Ochr.bodyReturns; keeps_go

theorem kzero_endAll :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.endAll 0) := by
  unfold Ochr.endAll; keeps_go

theorem kzero_obsResult :
    ∀ (r : Value) (T : Option Value) (σw? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.obsResult 0 r T σw?) := by
  intro r T σw?
  unfold Ochr.obsResult; keeps_go

theorem kzero_endTopLoan :
    ∀ (l : Nat) (site : String) (p? : Option Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endTopLoan 0 l site p?) := by
  intro l site p?
  unfold Ochr.endTopLoan; keeps_go

theorem kzero_accessPath :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessPath 0 p) := by
  intro p
  unfold Ochr.accessPath; keeps_go

theorem kzero_accessInside :
    ∀ (p : Place) (owned : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessInside 0 p owned) := by
  intro p owned
  unfold Ochr.accessInside; keeps_go

theorem kzero_openWrite :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.openWrite 0 p) := by
  intro p
  unfold Ochr.openWrite; keeps_go

theorem kzero_accessNeutralHead :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessNeutralHead 0 p) := by
  intro p
  unfold Ochr.accessNeutralHead; keeps_go

theorem kzero_readPlace :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.readPlace 0 p) := by
  intro p
  unfold Ochr.readPlace; keeps_go

theorem kzero_copyRead :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.copyRead 0 p) := by
  intro p
  unfold Ochr.copyRead; keeps_go

theorem kzero_borrowPlace :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.borrowPlace 0 p) := by
  intro p
  unfold Ochr.borrowPlace; keeps_go

theorem kzero_assignPlace :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.assignPlace 0 p) := by
  intro p
  unfold Ochr.assignPlace; keeps_go

theorem kzero_dropTopBind :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropTopBind 0) := by
  unfold Ochr.dropTopBind; keeps_go

theorem kzero_endLoansOfTopBind :
    ∀ (f : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopBind 0 f) := by
  intro f
  unfold Ochr.endLoansOfTopBind; keeps_go

theorem kzero_dropValue :
    ∀ (v : Value) (T : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropValue 0 v T) := by
  intro v T
  unfold Ochr.dropValue; keeps_go

theorem kzero_endLoansOfTopTemp :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopTemp 0) := by
  unfold Ochr.endLoansOfTopTemp; keeps_go

theorem kzero_popFrame :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.popFrame 0) := by
  unfold Ochr.popFrame; keeps_go

theorem kzero_popBody :
    ∀ (start : Option Env) (v : Value) (T : Option Value) (site : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.popBody 0 start v T site) := by
  intro start v T site
  unfold Ochr.popBody; keeps_go

theorem kzero_placeTypeQ :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType? 0 p) := by
  intro p
  unfold Ochr.placeType?; keeps_go

theorem kzero_placeType :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType 0 p) := by
  intro p
  unfold Ochr.placeType; keeps_go

theorem kzero_natPlace :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natPlace 0 q) := by
  intro q
  unfold Ochr.natPlace; keeps_go

theorem kzero_projIn :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projIn 0 p) := by
  intro p
  unfold Ochr.projIn; keeps_go

theorem kzero_projMatch :
    ∀ (q : Place) (i : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projMatch 0 q i) := by
  intro q i
  unfold Ochr.projMatch; keeps_go

theorem kzero_projStep :
    ∀ (s : Place × Nat × (Place → Place)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projStep 0 s) := by
  intro s
  unfold Ochr.projStep; keeps_go

theorem kzero_depFieldType :
    ∀ (d : IndDecl) (ps : List Value) (g : FieldRef) (q : Place) (declared : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.depFieldType 0 d ps g q declared) := by
  intro d ps g q declared
  unfold Ochr.depFieldType; keeps_go

theorem kzero_fieldDeclType :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldDeclType 0 p) := by
  intro p
  unfold Ochr.fieldDeclType; keeps_go

theorem kzero_packedErr :
    ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.packedErr 0 v T) := by
  intro v T
  unfold Ochr.packedErr; keeps_go

theorem kzero_convVal :
    ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convVal 0 v T) := by
  intro v T
  unfold Ochr.convVal; keeps_go

theorem kzero_valTypeQ :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType? 0 v) := by
  intro v
  unfold Ochr.valType?; keeps_go

theorem kzero_valType :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType 0 v) := by
  intro v
  unfold Ochr.valType; keeps_go

theorem kzero_sealedType :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.sealedType 0 t) := by
  intro t
  have e : Ochr.sealedType 0 t = privately (unlocated (exhausted "out of fuel")) := rfl
  rw [e]; keeps_go

theorem kzero_fieldTele :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat) (val : Nat → Value → M Value) (hval : ∀ i v, ∀ S₀ : MState, KeepsIn S₀ (val i v)) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTele 0 d ps c val upto) := by
  intro d ps c val hval upto
  unfold Ochr.fieldTele; keeps_go

theorem kzero_fieldTypes :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypes 0 d ps c) := by
  intro d ps c
  unfold Ochr.fieldTypes; keeps_go

theorem kzero_fieldTypesOf :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat) (fs : List Value) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypesOf 0 d ps c fs upto) := by
  intro d ps c fs upto
  unfold Ochr.fieldTypesOf; keeps_go

theorem kzero_fieldsGeneric :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldsGeneric 0 d ps c) := by
  intro d ps c
  unfold Ochr.fieldsGeneric; keeps_go

theorem kzero_fieldTypeAt :
    ∀ (d : IndDecl) (sol : Array (Option Value)) (c : Nat) (i : Nat) (earlier : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypeAt 0 d sol c i earlier) := by
  intro d sol c i earlier
  unfold Ochr.fieldTypeAt; keeps_go

theorem kzero_indValTypeQ :
    ∀ (t : String) (c : Nat) (fs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.indValType? 0 t c fs) := by
  intro t c fs
  unfold Ochr.indValType?; keeps_go

theorem kzero_bindDataFields :
    ∀ (p : Place) (d : IndDecl) (ps : List Value) (c : Nat) (arm : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindDataFields 0 p d ps c arm) := by
  intro p d ps c arm
  unfold Ochr.bindDataFields; keeps_go

theorem kzero_piSort :
    ∀ (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.piSort 0 T) := by
  intro T
  unfold Ochr.piSort; keeps_go

theorem kzero_evalType :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalType 0 t) := by
  intro t
  have e : Ochr.evalType 0 t = inStatement (exhausted "out of fuel") := rfl
  rw [e]; keeps_go

theorem kzero_capture :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.capture 0 t) := by
  intro t
  unfold Ochr.capture; keeps_go

theorem kzero_conv :
    ∀ (v : Value) (w : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.conv 0 v w) := by
  intro v w
  unfold Ochr.conv; keeps_go

theorem kzero_convList :
    ∀ (as : List Value) (bs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convList 0 as bs) := by
  intro as bs
  unfold Ochr.convList; keeps_go

theorem kzero_convTList :
    ∀ (as : List Term) (bs : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convTList 0 as bs) := by
  intro as bs
  unfold Ochr.convTList; keeps_go

theorem kzero_convPi :
    ∀ (P : Value) (Q : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convPi 0 P Q) := by
  intro P Q
  unfold Ochr.convPi; keeps_go

theorem kzero_convT :
    ∀ (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convT 0 t u) := by
  intro t u
  unfold Ochr.convT; keeps_go

theorem kzero_convFn :
    ∀ (f : Value) (g : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFn 0 f g) := by
  intro f g
  unfold Ochr.convFn; keeps_go

theorem kzero_convFnRun :
    ∀ (f : Value) (g : Value) (pf : Value) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFnRun 0 f g pf cs hs ds c) := by
  intro f g pf cs hs ds c
  unfold Ochr.convFnRun; keeps_go

theorem kzero_mkEqM :
    ∀ (A : Value) (a : Value) (b : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.mkEqM 0 A a b) := by
  intro A a b
  unfold Ochr.mkEqM; keeps_go

theorem kzero_rewriteGoal :
    ∀ (rev : Bool) (h : Term) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.rewriteGoal 0 rev h G) := by
  intro rev h G
  unfold Ochr.rewriteGoal; keeps_go

theorem kzero_expectTy :
    ∀ (what : String) (T : Option Value) (A : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.expectTy 0 what T A) := by
  intro what T A
  unfold Ochr.expectTy; keeps_go

theorem kzero_eval :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.eval 0 typed t hint given) := by
  intro typed t hint given
  unfold Ochr.eval; keeps_go

theorem kzero_evalAt :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalAt 0 typed t hint given) := by
  intro typed t hint given
  unfold Ochr.evalAt; keeps_go

theorem kzero_jMotiveAt :
    ∀ (A : Term) (P : Term) (av : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.jMotiveAt 0 A P av) := by
  intro A P av
  unfold Ochr.jMotiveAt; keeps_go

theorem kzero_evalCore :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCore 0 typed t hint given) := by
  intro typed t hint given
  unfold Ochr.evalCore; keeps_go

theorem kzero_unknownLent :
    ∀ (what : String) (ls : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.unknownLent 0 what ls) := by
  intro what ls
  unfold Ochr.unknownLent; keeps_go

theorem kzero_lentProofAssign :
    ∀ (p : Place) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentProofAssign 0 p u) := by
  intro p u
  unfold Ochr.lentProofAssign; keeps_go

theorem kzero_lentLeafCheck :
    ∀ (p : Place) (Tv : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentLeafCheck 0 p Tv) := by
  intro p Tv
  unfold Ochr.lentLeafCheck; keeps_go

theorem kzero_evalTInd :
    ∀ (typed : Bool) (n : String) (as : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalTInd 0 typed n as) := by
  intro typed n as
  unfold Ochr.evalTInd; keeps_go

theorem kzero_evalParams :
    ∀ (n : String) (as : List Term) (typed : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalParams 0 n as typed) := by
  intro n as typed
  unfold Ochr.evalParams; keeps_go

theorem kzero_checkParams :
    ∀ (d : IndDecl) (n : String) (vs : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkParams 0 d n vs tys) := by
  intro d n vs tys
  unfold Ochr.checkParams; keeps_go

theorem kzero_evalCtor :
    ∀ (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts : List Term) (as : List Term) (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCtor 0 typed ty c h pts as hint) := by
  intro typed ty c h pts as hint
  unfold Ochr.evalCtor; keeps_go

theorem kzero_stmtCallee :
    ∀ (fv : Value) (fT : Option Value) (cls? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stmtCallee 0 fv fT cls?) := by
  intro fv fT cls?
  unfold Ochr.stmtCallee; keeps_go

theorem kzero_evalCall :
    ∀ (typed : Bool) (f : Term) (as : List Term) (head : Bool) (cls? : Option Nat) (res? : Option DeclInfo) (given : Option (Value × List Value)) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCall 0 typed f as head cls? res? given blockRun blockHint) := by
  intro typed f as head cls? res? given blockRun blockHint
  unfold Ochr.evalCall; keeps_go

theorem kzero_argHint :
    ∀ (fv : Value) (fT : Option Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.argHint 0 fv fT ws) := by
  intro fv fT ws
  unfold Ochr.argHint; keeps_go

theorem kzero_funTypeQ :
    ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType? 0 fv fT) := by
  intro fv fT
  unfold Ochr.funType?; keeps_go

theorem kzero_funType :
    ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType 0 fv fT) := by
  intro fv fT
  unfold Ochr.funType; keeps_go

theorem kzero_callType :
    ∀ (piTy : Value) (ws : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callType 0 piTy ws tys) := by
  intro piTy ws tys
  unfold Ochr.callType; keeps_go

theorem kzero_declCallType :
    ∀ (piTy : Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.declCallType 0 piTy ws) := by
  intro piTy ws
  unfold Ochr.declCallType; keeps_go

theorem kzero_forceHint :
    ∀ (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.forceHint 0 hint) := by
  intro hint
  unfold Ochr.forceHint; keeps_go

theorem kzero_paramTypes :
    ∀ (piTy : Value) (ws : List Value) (need : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.paramTypes 0 piTy ws need) := by
  intro piTy ws need
  unfold Ochr.paramTypes; keeps_go

theorem kzero_bindTyQ :
    ∀ (pos : Pos), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindTy? 0 pos) := by
  intro pos
  unfold Ochr.bindTy?; keeps_go

theorem kzero_endBorrowArgs :
    ∀ (n : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrowArgs 0 n) := by
  intro n
  unfold Ochr.endBorrowArgs; keeps_go

theorem kzero_runBody :
    ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBody 0 fv cs t rd ws B blockRun blockHint) := by
  intro fv cs t rd ws B blockRun blockHint
  unfold Ochr.runBody; keeps_go

theorem kzero_runBodyCore :
    ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBodyCore 0 fv cs t rd ws B self hs ds c dec body blockRun blockHint) := by
  intro fv cs t rd ws B self hs ds c dec body blockRun blockHint
  unfold Ochr.runBodyCore; keeps_go

theorem kzero_callFn :
    ∀ (typed : Bool) (fT : Option Value) (n : Nat) (tys : Array (Option Value)) (head : Bool) (cls? : Option Nat) (recUid? : Option Nat) (res : DeclInfo) (fills : Array Bool) (want : Bool) (defer : Bool) (resTy : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callFn 0 typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint) := by
  intro typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint
  unfold Ochr.callFn; keeps_go

theorem kzero_closeCall :
    ∀ (n : Nat) (kind : Kind) (res : DeclInfo) (fills : Array Bool) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeCall 0 n kind res fills tys) := by
  intro n kind res fills tys
  unfold Ochr.closeCall; keeps_go

theorem kzero_refine :
    ∀ (σ : Nat) (r : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.refine 0 σ r) := by
  intro σ r
  unfold Ochr.refine; keeps_go

theorem kzero_evalMatch :
    ∀ (typed : Bool) (p : Place) (z : Term) (s : Term) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatch 0 typed p z s expected tail) := by
  intro typed p z s expected tail
  unfold Ochr.evalMatch; keeps_go

theorem kzero_natScrutinee :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natScrutinee 0 p) := by
  intro p
  unfold Ochr.natScrutinee; keeps_go

theorem kzero_generalizeNeutral :
    ∀ (p : Place) (n : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeNeutral 0 p n) := by
  intro p n hn
  unfold Ochr.generalizeNeutral; keeps_go

theorem kzero_renormAll :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormAll 0) := by
  unfold Ochr.renormAll; keeps_go

theorem kzero_renormV :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormV 0 v) := by
  intro v
  unfold Ochr.renormV; keeps_go

theorem kzero_renormT :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormT 0 t) := by
  intro t
  unfold Ochr.renormT; keeps_go

theorem kzero_splitThenClose :
    ∀ (p : Place) (z : Term) (s : Term) (σ : Option Nat) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitThenClose 0 p z s σ expected) := by
  intro p z s σ expected
  unfold Ochr.splitThenClose; keeps_go

theorem kzero_splitArmsThenClose :
    ∀ (mt : Term) (σ? : Option Nat) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitArmsThenClose 0 mt σ? arms expected) := by
  intro mt σ? arms harms expected
  unfold Ochr.splitArmsThenClose; keeps_go

theorem kzero_blockCall :
    ∀ (typed : Bool) (mt : Term) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCall 0 typed mt arms expected) := by
  intro typed mt arms harms expected
  unfold Ochr.blockCall; keeps_go

theorem kzero_ctorRefinement :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.ctorRefinement 0 d ps c) := by
  intro d ps c
  unfold Ochr.ctorRefinement; keeps_go

theorem kzero_scrutType :
    ∀ (p : Place) (ty : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.scrutType 0 p ty) := by
  intro p ty
  unfold Ochr.scrutType; keeps_go

theorem kzero_evalMatchByType :
    ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchByType 0 typed p ty arms expected tail) := by
  intro typed p ty arms expected tail
  unfold Ochr.evalMatchByType; keeps_go

theorem kzero_evalMatchInd :
    ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchInd 0 typed p ty arms expected tail) := by
  intro typed p ty arms expected tail
  unfold Ochr.evalMatchInd; keeps_go

theorem kzero_etaInPlace :
    ∀ (σ : Nat) (d : IndDecl) (ps : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaInPlace 0 σ d ps) := by
  intro σ d ps
  unfold Ochr.etaInPlace; keeps_go

theorem kzero_etaPlace :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaPlace 0 q) := by
  intro q
  unfold Ochr.etaPlace; keeps_go

theorem kzero_movedPlace :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.movedPlace 0 q) := by
  intro q
  unfold Ochr.movedPlace; keeps_go

theorem kzero_staticJoin :
    ∀ (mt : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.staticJoin 0 mt) := by
  intro mt
  unfold Ochr.staticJoin; keeps_go

theorem kzero_joinDrop :
    ∀ (mt : Term) (run : M (Value × Option Value)) (hrun : ∀ S₀ : MState, KeepsIn S₀ run), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinDrop 0 mt run) := by
  intro mt run hrun
  unfold Ochr.joinDrop; keeps_go

theorem kzero_joinCont :
    ∀ (mt : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinCont 0 mt k) := by
  intro mt k hk
  unfold Ochr.joinCont; keeps_go

theorem kzero_entryAccess :
    ∀ (capsS : Array (Place × Nat)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.entryAccess 0 capsS) := by
  intro capsS
  unfold Ochr.entryAccess; keeps_go

theorem kzero_dropAtJoin :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropAtJoin 0 q) := by
  intro q
  unfold Ochr.dropAtJoin; keeps_go

theorem kzero_blockCaptures :
    ∀ (mt : Term) (armMovedAll : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCaptures 0 mt armMovedAll) := by
  intro mt armMovedAll
  unfold Ochr.blockCaptures; keeps_go

theorem kzero_closeBlock :
    ∀ (mt : Term) (arms : List BlockArm) (harms : ∀ a ∈ arms, ∀ b, ∀ S₀ : MState, KeepsIn S₀ (a.setup b)) (B? : Option Value) (unchecked : Option (Bool × Option Value)) (goal? : Option (Value × (Value → Value → String))), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeBlock 0 mt arms B? unchecked goal?) := by
  intro mt arms harms B? unchecked goal?
  unfold Ochr.closeBlock; keeps_go

theorem kzero_observe :
    ∀ (typed : Bool) (t : Term) (A : Value) (W : List Pos) (refs : List (Place × Value × Value)) (consumed : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.observe 0 typed t A W refs consumed) := by
  intro typed t A W refs consumed
  have e : Ochr.observe 0 typed t A W refs consumed = inStatement (exhausted "out of fuel") := rfl
  rw [e]; keeps_go

theorem kzero_idType :
    ∀ (typed : Bool) (A : Term) (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.idType 0 typed A t u) := by
  intro typed A t u
  unfold Ochr.idType; keeps_go

theorem kzero_stuckScrutinee :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stuckScrutinee 0 t) := by
  intro t
  unfold Ochr.stuckScrutinee; keeps_go

theorem kzero_findSplit :
    ∀ (f : String) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.findSplit 0 f G) := by
  intro f G
  unfold Ochr.findSplit; keeps_go

theorem kzero_generalizeFound :
    ∀ (n : Value) (T : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeFound 0 n T) := by
  intro n T hn
  unfold Ochr.generalizeFound; keeps_go

theorem kzero_splitTarget :
    ∀ (f : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitTarget 0 f) := by
  intro f
  unfold Ochr.splitTarget; keeps_go

theorem kzero_checkTail :
    ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTail 0 t k) := by
  intro t k hk
  unfold Ochr.checkTail; keeps_go

theorem kzero_checkTailAt :
    ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTailAt 0 t k) := by
  intro t k hk
  unfold Ochr.checkTailAt; keeps_go

theorem kzero_checkFix :
    ∀ (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat)) (rd : List (DeclInfo × Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkFix 0 fv cs t capRec rd) := by
  intro fv cs t capRec rd
  unfold Ochr.checkFix; keeps_go

end Ochr.Meaning.Steps.Machine
