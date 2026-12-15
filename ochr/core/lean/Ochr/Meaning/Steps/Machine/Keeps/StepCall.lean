import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): calls

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_unknownLent (ih : MachineKeeps nf) :
    ∀ (what : String) (ls : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.unknownLent ((nf + 1)) what ls) := by
  intro what ls
  unfold Ochr.unknownLent; keeps_go ih

theorem kstep_lentLeafCheck (ih : MachineKeeps nf) :
    ∀ (p : Place) (Tv : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentLeafCheck ((nf + 1)) p Tv) := by
  intro p Tv
  unfold Ochr.lentLeafCheck; keeps_go ih

theorem kstep_stmtCallee (ih : MachineKeeps nf) :
    ∀ (fv : Value) (fT : Option Value) (cls? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stmtCallee ((nf + 1)) fv fT cls?) := by
  intro fv fT cls?
  unfold Ochr.stmtCallee; keeps_go ih

theorem kstep_evalCall (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (f : Term) (as : List Term) (head : Bool) (cls? : Option Nat) (res? : Option DeclInfo) (given : Option (Value × List Value)) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCall ((nf + 1)) typed f as head cls? res? given blockRun blockHint) := by
  intro typed f as head cls? res? given blockRun blockHint
  unfold Ochr.evalCall; keeps_go ih

theorem kstep_argHint (ih : MachineKeeps nf) :
    ∀ (fv : Value) (fT : Option Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.argHint ((nf + 1)) fv fT ws) := by
  intro fv fT ws
  unfold Ochr.argHint; keeps_go ih

theorem kstep_funTypeQ (ih : MachineKeeps nf) :
    ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType? ((nf + 1)) fv fT) := by
  intro fv fT
  unfold Ochr.funType?; keeps_go ih

theorem kstep_funType (ih : MachineKeeps nf) :
    ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.funType ((nf + 1)) fv fT) := by
  intro fv fT
  unfold Ochr.funType; keeps_go ih

theorem kstep_callType (ih : MachineKeeps nf) :
    ∀ (piTy : Value) (ws : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callType ((nf + 1)) piTy ws tys) := by
  intro piTy ws tys
  unfold Ochr.callType; keeps_go ih

theorem kstep_declCallType (ih : MachineKeeps nf) :
    ∀ (piTy : Value) (ws : Array Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.declCallType ((nf + 1)) piTy ws) := by
  intro piTy ws
  unfold Ochr.declCallType; keeps_go ih

theorem kstep_forceHint (ih : MachineKeeps nf) :
    ∀ (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.forceHint ((nf + 1)) hint) := by
  intro hint
  unfold Ochr.forceHint; keeps_go ih

theorem kstep_paramTypes (ih : MachineKeeps nf) :
    ∀ (piTy : Value) (ws : List Value) (need : List Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.paramTypes ((nf + 1)) piTy ws need) := by
  intro piTy ws need
  unfold Ochr.paramTypes; keeps_go ih

theorem kstep_bindTyQ (ih : MachineKeeps nf) :
    ∀ (pos : Pos), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindTy? ((nf + 1)) pos) := by
  intro pos
  unfold Ochr.bindTy?; keeps_go ih

theorem kstep_endBorrowArgs (ih : MachineKeeps nf) :
    ∀ (n : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrowArgs ((nf + 1)) n) := by
  intro n
  unfold Ochr.endBorrowArgs; keeps_go ih

theorem kstep_runBody (ih : MachineKeeps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBody ((nf + 1)) fv cs t rd ws B blockRun blockHint) := by
  intro fv cs t rd ws B blockRun blockHint
  unfold Ochr.runBody; keeps_go ih

theorem kstep_runBodyCore (ih : MachineKeeps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.runBodyCore ((nf + 1)) fv cs t rd ws B self hs ds c dec body blockRun blockHint) := by
  intro fv cs t rd ws B self hs ds c dec body blockRun blockHint
  unfold Ochr.runBodyCore; keeps_go ih

set_option maxHeartbeats 16000000 in
theorem kstep_callFn (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (fT : Option Value) (n : Nat) (tys : Array (Option Value)) (head : Bool) (cls? : Option Nat) (recUid? : Option Nat) (res : DeclInfo) (fills : Array Bool) (want : Bool) (defer : Bool) (resTy : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.callFn ((nf + 1)) typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint) := by
  intro typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint
  unfold Ochr.callFn; keeps_go ih

theorem kstep_closeCall (ih : MachineKeeps nf) :
    ∀ (n : Nat) (kind : Kind) (res : DeclInfo) (fills : Array Bool) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeCall ((nf + 1)) n kind res fills tys) := by
  intro n kind res fills tys
  unfold Ochr.closeCall; keeps_go ih

end Ochr.Meaning.Steps.Machine
