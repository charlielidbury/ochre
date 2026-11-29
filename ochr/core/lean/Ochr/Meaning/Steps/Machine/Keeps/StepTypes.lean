import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): values' types, fields, captures

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_packedErr (ih : MachineKeeps nf) :
    ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.packedErr ((nf + 1)) v T) := by
  intro v T
  unfold Ochr.packedErr; keeps_go ih

theorem kstep_convVal (ih : MachineKeeps nf) :
    ∀ (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convVal ((nf + 1)) v T) := by
  intro v T
  unfold Ochr.convVal; keeps_go ih

theorem kstep_valTypeQ (ih : MachineKeeps nf) :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType? ((nf + 1)) v) := by
  intro v
  unfold Ochr.valType?; keeps_go ih

theorem kstep_valType (ih : MachineKeeps nf) :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.valType ((nf + 1)) v) := by
  intro v
  unfold Ochr.valType; keeps_go ih

theorem kstep_sealedTypeQ (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.sealedType? ((nf + 1)) t) := by
  intro t
  unfold Ochr.sealedType?; keeps_go ih

theorem kstep_fieldDeclType (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldDeclType ((nf + 1)) p) := by
  intro p
  unfold Ochr.fieldDeclType; keeps_go ih

theorem kstep_fieldTele (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat) (val : Nat → Value → M Value) (hval : ∀ i v, ∀ S₀ : MState, KeepsIn S₀ (val i v)) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTele ((nf + 1)) d ps c val upto) := by
  intro d ps c val hval upto
  unfold Ochr.fieldTele; keeps_go ih

theorem kstep_fieldTypes (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypes ((nf + 1)) d ps c) := by
  intro d ps c
  unfold Ochr.fieldTypes; keeps_go ih

theorem kstep_fieldTypesOf (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat) (fs : List Value) (upto : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypesOf ((nf + 1)) d ps c fs upto) := by
  intro d ps c fs upto
  unfold Ochr.fieldTypesOf; keeps_go ih

theorem kstep_fieldsGeneric (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldsGeneric ((nf + 1)) d ps c) := by
  intro d ps c
  unfold Ochr.fieldsGeneric; keeps_go ih

theorem kstep_fieldTypeAt (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (sol : Array (Option Value)) (c : Nat) (i : Nat) (earlier : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.fieldTypeAt ((nf + 1)) d sol c i earlier) := by
  intro d sol c i earlier
  unfold Ochr.fieldTypeAt; keeps_go ih

theorem kstep_indValTypeQ (ih : MachineKeeps nf) :
    ∀ (t : String) (c : Nat) (fs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.indValType? ((nf + 1)) t c fs) := by
  intro t c fs
  unfold Ochr.indValType?; keeps_go ih

theorem kstep_bindDataFields (ih : MachineKeeps nf) :
    ∀ (p : Place) (d : IndDecl) (ps : List Value) (c : Nat) (arm : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bindDataFields ((nf + 1)) p d ps c arm) := by
  intro p d ps c arm
  unfold Ochr.bindDataFields; keeps_go ih

theorem kstep_piSort (ih : MachineKeeps nf) :
    ∀ (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.piSort ((nf + 1)) T) := by
  intro T
  unfold Ochr.piSort; keeps_go ih


theorem kstep_evalType (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalType ((nf + 1)) t) := by
  intro t
  rw [evalType_succ]; keeps_go ih

theorem kstep_capture (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.capture ((nf + 1)) t) := by
  intro t
  unfold Ochr.capture; keeps_go ih

end Ochr.Meaning.Steps.Machine
