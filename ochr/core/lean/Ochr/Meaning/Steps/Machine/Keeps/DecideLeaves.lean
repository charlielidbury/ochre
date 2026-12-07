import Ochr.Meaning.Steps.Machine.Keeps.EnvLeaves
import Ochr.Meaning.Steps.Machine.DecideLeaves

/-!
# `KeepsIn` for the decision procedures (lead53, docs/31 D308; ported from `DecideLeaves.lean`) (`Decide.lean`)

The functions `Slice.decideKeep` covers keep the state, so they keep the tables. The others of
`Decide.lean`'s block the machine calls (`pushCaps` writes a frame; `freshAbsR`, `absOf`,
`absAt`, `genericValue` make unknowns) and the join's syntactic readers (`jdMoves`, `jdAssigns`)
are walked here, by induction on the fuel where they recur.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

variable {A : MState}

section keep
variable (fuel : Nat)
@[keeps] theorem keepsIn_placeDecl sc p : KeepsIn A (placeDecl fuel sc p) := keepsIn_of_keep ((decideKeep fuel).1 sc p)
@[keeps] theorem keepsIn_fieldAt r n c i : KeepsIn A (fieldAt fuel r n c i) :=
  keepsIn_of_keep ((decideKeep fuel).2.1 r n c i)
@[keeps] theorem keepsIn_fieldDecl d args c i : KeepsIn A (fieldDecl fuel d args c i) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.1 d args c i)
@[keeps] theorem keepsIn_declCopy r : KeepsIn A (declCopy fuel r) := keepsIn_of_keep ((decideKeep fuel).2.2.2.1 r)
@[keeps] theorem keepsIn_callDecl F as sc ns : KeepsIn A (callDecl fuel F as sc ns) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.1 F as sc ns)
@[keeps] theorem keepsIn_closedTypeDecl T : KeepsIn A (closedTypeDecl fuel T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.1 T)
@[keeps] theorem keepsIn_sortOf T : KeepsIn A (sortOf fuel T) := keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.1 T)
@[keeps] theorem keepsIn_declSort sc ns T : KeepsIn A (declSort fuel sc ns T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.1 sc ns T)
@[keeps] theorem keepsIn_declOf chk sc ns t : KeepsIn A (declOf fuel chk sc ns t) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.1 chk sc ns t)
@[keeps] theorem keepsIn_typeDecl chk sc ns T vis tsc : KeepsIn A (typeDecl fuel chk sc ns T vis tsc) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.1 chk sc ns T vis tsc)
@[keeps] theorem keepsIn_typePos chk sc ns T : KeepsIn A (typePos fuel chk sc ns T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns T)
@[keeps] theorem keepsIn_telescope chk sc ns hs ds : KeepsIn A (telescope fuel chk sc ns hs ds) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns hs ds)
@[keeps] theorem keepsIn_valueDecl v : KeepsIn A (valueDecl fuel v) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v)
@[keeps] theorem keepsIn_valTypeDecl T : KeepsIn A (valTypeDecl fuel T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[keeps] theorem keepsIn_isPropV T : KeepsIn A (isPropV fuel T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[keeps] theorem keepsIn_fnClass T : KeepsIn A (fnClass fuel T) :=
  keepsIn_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T)
end keep

@[keeps] theorem keepsIn_liveDecl i : KeepsIn A (liveDecl i) := keepsIn_of_keep (keep_liveDecl i)
@[keeps] theorem keepsIn_absReading σ : KeepsIn A (absReading σ) := keepsIn_of_keep (keep_absReading σ)
@[keeps] theorem keepsIn_capReadings cs rd : KeepsIn A (capReadings cs rd) := keepsIn_of_keep (keep_capReadings cs rd)
@[keeps] theorem keepsIn_fieldTermIsProp d FT : KeepsIn A (fieldTermIsProp d FT) :=
  keepsIn_of_keep (keep_fieldTermIsProp d FT)
@[keeps] theorem keepsIn_fieldIsProof g : KeepsIn A (fieldIsProof g) := keepsIn_of_keep (keep_fieldIsProof g)
@[keeps] theorem keepsIn_ctorIsProof ty : KeepsIn A (ctorIsProof ty) := keepsIn_of_keep (keep_ctorIsProof ty)
@[keeps] theorem keepsIn_preFlags t d : KeepsIn A (preFlags t d) := keepsIn_of_keep (keep_preFlags t d)
@[keeps] theorem keepsIn_refineDecl d : KeepsIn A (refineDecl d) := keepsIn_of_keep (keep_refineDecl d)
@[keeps] theorem keepsIn_sealedSort? t : KeepsIn A (sealedSort? t) := keepsIn_of_keep (keep_sealedSort t)
@[keeps] theorem keepsIn_largeElim d : KeepsIn A (largeElim d) := by unfold largeElim; keeps_go
@[keeps] theorem keepsIn_byTypeMatch ty arms : KeepsIn A (byTypeMatch ty arms) := by unfold byTypeMatch; keeps_go

@[keeps] theorem keepsIn_sortOf? fuel T : KeepsIn A (sortOf? fuel T) := by
  cases fuel <;> (unfold sortOf?; keeps_go)
@[keeps] theorem keepsIn_isBorrowable fuel T : KeepsIn A (isBorrowable fuel T) := by
  cases fuel <;> (unfold isBorrowable; keeps_go)
@[keeps] theorem keepsIn_paramDecls fuel cs rd hs ds c : KeepsIn A (Ochr.paramDecls fuel cs rd hs ds c) := by
  cases fuel <;> (unfold Ochr.paramDecls; keeps_go)
@[keeps] theorem keepsIn_inferablePos fuel d i : KeepsIn A (inferablePos fuel d i) := by
  cases fuel <;> (unfold inferablePos; keeps_go)
@[keeps] theorem keepsIn_inferFrom fuel FT : KeepsIn A (inferFrom fuel FT) := by
  induction fuel generalizing FT with
  | zero => unfold inferFrom; keeps_go
  | succ n ih => unfold inferFrom; keeps_go
@[keeps] theorem keepsIn_fieldIsLeaf fuel d c i : KeepsIn A (fieldIsLeaf fuel d c i) := by
  cases fuel <;> (unfold fieldIsLeaf; keeps_go)
-- D165 (merged by mc5): which fields a write blanks, read from the declarations
@[keeps] theorem keepsIn_invalidated fuel p : KeepsIn A (invalidated fuel p) := by
  unfold invalidated; keeps_go
@[keeps] theorem keepsIn_stmtArgInPlace fuel a : KeepsIn A (stmtArgInPlace fuel a) := by
  unfold stmtArgInPlace; keeps_go
@[keeps] theorem keepsIn_pushCaps fuel cs rd : KeepsIn A (pushCaps fuel cs rd) := by
  cases fuel <;> (unfold pushCaps; keeps_go)
@[keeps] theorem keepsIn_paramFlags fuel cs rd ds : KeepsIn A (paramFlags fuel cs rd ds) := by
  cases fuel <;> (unfold paramFlags; keeps_go)
@[keeps] theorem keepsIn_leafProof fuel t v : KeepsIn A (leafProof fuel t v) := by
  induction fuel generalizing t v with
  | zero => unfold leafProof; keeps_go
  | succ n ih => unfold leafProof; keeps_go
@[keeps] theorem keepsIn_typeClass fuel T : KeepsIn A (typeClass fuel T) := by
  cases fuel <;> (unfold typeClass; keeps_go)
@[keeps] theorem keepsIn_jErased fuel P : KeepsIn A (jErased fuel P) := by
  cases fuel <;> (unfold jErased; keeps_go)
@[keeps] theorem keepsIn_kindOf fuel B : KeepsIn A (kindOf fuel B) := by
  cases fuel <;> (unfold kindOf; keeps_go)
@[keeps] theorem keepsIn_declKind fuel piTy : KeepsIn A (declKind fuel piTy) := by
  cases fuel <;> (unfold declKind; keeps_go)
/-- The reading `freshAbsR` freezes is a sort only at that sort's type. -/
theorem retK_valTypeDecl (fuel : Nat) (T : Value) :
    RetK (valTypeDecl fuel T) (fun d => ∀ l, d = .sort l → T = .sort l) := by
  unfold valTypeDecl
  refine RetK.withLive' ?_
  cases fuel with
  | zero => exact RetK.exhausted'
  | succ n =>
    dsimp only
    split
    · exact RetK.pure' fun l h => by cases h; rfl
    · exact RetK.bind' fun _ => RetK.bind' fun _ => RetK.bind' fun _ => RetK.pure' fun l h => by cases h
    · exact RetK.bind' fun _ => RetK.pure' fun l h => by cases h
    · exact RetK.bind' fun b => RetK.pure' fun l h => by split at h <;> cases h

@[keeps] theorem keepsIn_freshAbsR fuel T : KeepsIn A (freshAbsR fuel T) := by
  cases fuel with
  | zero => unfold freshAbsR; keeps_go
  | succ n =>
    unfold freshAbsR
    exact keepsIn_bind_ret (keepsIn_valTypeDecl _ _) (retK_valTypeDecl n T) fun d hd => keepsIn_freshAbs T d hd
@[keeps] theorem keepsIn_absOf fuel T : KeepsIn A (absOf fuel T) := by
  cases fuel <;> (unfold absOf; keeps_go)
@[keeps] theorem keepsIn_absAt fuel d T : KeepsIn A (absAt fuel d T) := by
  cases fuel <;> (unfold absAt; keeps_go)
@[keeps] theorem keepsIn_genericValue fuel T d : KeepsIn A (genericValue fuel T d) := by
  cases fuel <;> (unfold genericValue; keeps_go)
@[keeps] theorem keepsIn_jdGrain fuel m : KeepsIn A (jdGrain fuel m) := by
  cases fuel <;> (unfold jdGrain; keeps_go)
@[keeps] theorem keepsIn_jdFns fuel sc t acc : KeepsIn A (jdFns fuel sc t acc) := by
  cases fuel <;> (unfold jdFns; keeps_go)

/-- The join's syntactic readers, at one fuel. -/
structure JdKeeps (n : Nat) : Prop where
  jdMoves : ∀ sc al t acc A, KeepsIn A (jdMoves n sc al t acc)
  jdMovesList : ∀ sc al ts acc A, KeepsIn A (jdMovesList n sc al ts acc)
  jdMatch : ∀ sc al t arms acc A, KeepsIn A (jdMatch n sc al t arms acc)
  jdAssigns : ∀ sc t acc A, KeepsIn A (jdAssigns n sc t acc)
  jdAssignsList : ∀ sc ts acc A, KeepsIn A (jdAssignsList n sc ts acc)

theorem jdKeeps : ∀ n, JdKeeps n
  | 0 => by
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; keeps_go) | (unfold Ochr.jdMatch; keeps_go) | (unfold Ochr.jdAssigns; keeps_go)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; keeps_go))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; keeps_go))
  | n + 1 => by
    have ih := jdKeeps n
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; keeps_go ih) | (unfold Ochr.jdMatch; keeps_go ih) | (unfold Ochr.jdAssigns; keeps_go ih)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; keeps_go ih))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; keeps_go ih))

@[keeps] theorem keepsIn_jdMoves fuel sc al t acc : KeepsIn A (jdMoves fuel sc al t acc) := (jdKeeps fuel).jdMoves sc al t acc _
@[keeps] theorem keepsIn_jdMovesList fuel sc al ts acc : KeepsIn A (jdMovesList fuel sc al ts acc) :=
  (jdKeeps fuel).jdMovesList sc al ts acc _
@[keeps] theorem keepsIn_jdMatch fuel sc al t arms acc : KeepsIn A (jdMatch fuel sc al t arms acc) :=
  (jdKeeps fuel).jdMatch sc al t arms acc _
@[keeps] theorem keepsIn_jdAssigns fuel sc t acc : KeepsIn A (jdAssigns fuel sc t acc) := (jdKeeps fuel).jdAssigns sc t acc _
@[keeps] theorem keepsIn_jdAssignsList fuel sc ts acc : KeepsIn A (jdAssignsList fuel sc ts acc) :=
  (jdKeeps fuel).jdAssignsList sc ts acc _

@[keeps] theorem keepsIn_typeState fuel t : KeepsIn A (typeState fuel t) := by
  cases fuel with
  | zero => unfold typeState; keeps_go
  | succ n => have ih : JdKeeps n := jdKeeps n; unfold typeState; keeps_go ih

end Ochr.Meaning.Steps.Machine
