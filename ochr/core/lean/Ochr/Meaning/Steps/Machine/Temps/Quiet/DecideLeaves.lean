import Ochr.Meaning.Steps.Machine.Temps.Quiet.EnvLeaves
import Ochr.Meaning.Steps.Machine.DecideLeaves

/-!
# `QIn` for the decision procedures (lead53, docs/31 D308; ported from `DecideLeaves.lean`) (`Decide.lean`)

The functions `Slice.decideKeep` covers keep the state, so they keep the tables. The others of
`Decide.lean`'s block the machine calls (`pushCaps` writes a frame; `freshAbsR`, `absOf`,
`absAt`, `genericValue` make unknowns) and the join's syntactic readers (`jdMoves`, `jdAssigns`)
are walked here, by induction on the fuel where they recur.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

variable {s₀ : MState} {F₀ P₀ : List Nat}

section keep
variable (fuel : Nat)
@[quiet] theorem qin_placeDecl sc p : QIn s₀ F₀ P₀ F₀ P₀ (placeDecl fuel sc p) := qin_of_keep ((decideKeep fuel).1 sc p)
@[quiet] theorem qin_fieldAt r n c i : QIn s₀ F₀ P₀ F₀ P₀ (fieldAt fuel r n c i) :=
  qin_of_keep ((decideKeep fuel).2.1 r n c i)
@[quiet] theorem qin_fieldDecl d args c i : QIn s₀ F₀ P₀ F₀ P₀ (fieldDecl fuel d args c i) :=
  qin_of_keep ((decideKeep fuel).2.2.1 d args c i)
@[quiet] theorem qin_declCopy r : QIn s₀ F₀ P₀ F₀ P₀ (declCopy fuel r) := qin_of_keep ((decideKeep fuel).2.2.2.1 r)
@[quiet] theorem qin_callDecl F as sc ns : QIn s₀ F₀ P₀ F₀ P₀ (callDecl fuel F as sc ns) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.1 F as sc ns)
@[quiet] theorem qin_closedTypeDecl T : QIn s₀ F₀ P₀ F₀ P₀ (closedTypeDecl fuel T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.1 T)
@[quiet] theorem qin_sortOf T : QIn s₀ F₀ P₀ F₀ P₀ (sortOf fuel T) := qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.1 T)
@[quiet] theorem qin_declSort sc ns T : QIn s₀ F₀ P₀ F₀ P₀ (declSort fuel sc ns T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.1 sc ns T)
@[quiet] theorem qin_declOf chk sc ns t : QIn s₀ F₀ P₀ F₀ P₀ (declOf fuel chk sc ns t) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.1 chk sc ns t)
@[quiet] theorem qin_typeDecl chk sc ns T vis tsc : QIn s₀ F₀ P₀ F₀ P₀ (typeDecl fuel chk sc ns T vis tsc) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.1 chk sc ns T vis tsc)
@[quiet] theorem qin_typePos chk sc ns T : QIn s₀ F₀ P₀ F₀ P₀ (typePos fuel chk sc ns T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns T)
@[quiet] theorem qin_telescope chk sc ns hs ds : QIn s₀ F₀ P₀ F₀ P₀ (telescope fuel chk sc ns hs ds) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns hs ds)
@[quiet] theorem qin_valueDecl v : QIn s₀ F₀ P₀ F₀ P₀ (valueDecl fuel v) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v)
@[quiet] theorem qin_valTypeDecl T : QIn s₀ F₀ P₀ F₀ P₀ (valTypeDecl fuel T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[quiet] theorem qin_isPropV T : QIn s₀ F₀ P₀ F₀ P₀ (isPropV fuel T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[quiet] theorem qin_fnClass T : QIn s₀ F₀ P₀ F₀ P₀ (fnClass fuel T) :=
  qin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T)
end keep

@[quiet] theorem qin_liveDecl i : QIn s₀ F₀ P₀ F₀ P₀ (liveDecl i) := qin_of_keep (keep_liveDecl i)
@[quiet] theorem qin_absReading σ : QIn s₀ F₀ P₀ F₀ P₀ (absReading σ) := qin_of_keep (keep_absReading σ)
@[quiet] theorem qin_capReadings cs rd : QIn s₀ F₀ P₀ F₀ P₀ (capReadings cs rd) := qin_of_keep (keep_capReadings cs rd)
@[quiet] theorem qin_fieldTermIsProp d FT : QIn s₀ F₀ P₀ F₀ P₀ (fieldTermIsProp d FT) :=
  qin_of_keep (keep_fieldTermIsProp d FT)
@[quiet] theorem qin_fieldIsProof g : QIn s₀ F₀ P₀ F₀ P₀ (fieldIsProof g) := qin_of_keep (keep_fieldIsProof g)
@[quiet] theorem qin_ctorIsProof ty : QIn s₀ F₀ P₀ F₀ P₀ (ctorIsProof ty) := qin_of_keep (keep_ctorIsProof ty)
@[quiet] theorem qin_preFlags t d : QIn s₀ F₀ P₀ F₀ P₀ (preFlags t d) := qin_of_keep (keep_preFlags t d)
@[quiet] theorem qin_refineDecl d : QIn s₀ F₀ P₀ F₀ P₀ (refineDecl d) := qin_of_keep (keep_refineDecl d)
@[quiet] theorem qin_sealedSort? t : QIn s₀ F₀ P₀ F₀ P₀ (sealedSort? t) := qin_of_keep (keep_sealedSort t)
@[quiet] theorem qin_largeElim d : QIn s₀ F₀ P₀ F₀ P₀ (largeElim d) := by unfold largeElim; qin_go
@[quiet] theorem qin_byTypeMatch ty arms : QIn s₀ F₀ P₀ F₀ P₀ (byTypeMatch ty arms) := by unfold byTypeMatch; qin_go

@[quiet] theorem qin_sortOf? fuel T : QIn s₀ F₀ P₀ F₀ P₀ (sortOf? fuel T) := by
  cases fuel <;> (unfold sortOf?; qin_go)
@[quiet] theorem qin_isBorrowable fuel T : QIn s₀ F₀ P₀ F₀ P₀ (isBorrowable fuel T) := by
  cases fuel <;> (unfold isBorrowable; qin_go)
@[quiet] theorem qin_paramDecls fuel cs rd hs ds c : QIn s₀ F₀ P₀ F₀ P₀ (Ochr.paramDecls fuel cs rd hs ds c) := by
  cases fuel <;> (unfold Ochr.paramDecls; qin_go)
@[quiet] theorem qin_inferablePos fuel d i : QIn s₀ F₀ P₀ F₀ P₀ (inferablePos fuel d i) := by
  cases fuel <;> (unfold inferablePos; qin_go)
@[quiet] theorem qin_inferFrom fuel FT : QIn s₀ F₀ P₀ F₀ P₀ (inferFrom fuel FT) := by
  induction fuel generalizing FT with
  | zero => unfold inferFrom; qin_go
  | succ n ih => unfold inferFrom; qin_go
@[quiet] theorem qin_fieldIsLeaf fuel d c i : QIn s₀ F₀ P₀ F₀ P₀ (fieldIsLeaf fuel d c i) := by
  cases fuel <;> (unfold fieldIsLeaf; qin_go)
-- D165 (merged by mc5): which fields a write blanks, read from the declarations
@[quiet] theorem qin_invalidated fuel p : QIn s₀ F₀ P₀ F₀ P₀ (invalidated fuel p) := by
  unfold invalidated; qin_go
@[quiet] theorem qin_stmtArgInPlace fuel a : QIn s₀ F₀ P₀ F₀ P₀ (stmtArgInPlace fuel a) := by
  unfold stmtArgInPlace; qin_go
@[quiet] theorem qin_pushCaps fuel cs rd : QIn s₀ F₀ P₀ F₀ P₀ (pushCaps fuel cs rd) := by
  cases fuel <;> (unfold pushCaps; qin_go)
@[quiet] theorem qin_paramFlags fuel cs rd ds : QIn s₀ F₀ P₀ F₀ P₀ (paramFlags fuel cs rd ds) := by
  cases fuel <;> (unfold paramFlags; qin_go)
@[quiet] theorem qin_leafProof fuel t v : QIn s₀ F₀ P₀ F₀ P₀ (leafProof fuel t v) := by
  induction fuel generalizing t v with
  | zero => unfold leafProof; qin_go
  | succ n ih => unfold leafProof; qin_go
@[quiet] theorem qin_typeClass fuel T : QIn s₀ F₀ P₀ F₀ P₀ (typeClass fuel T) := by
  cases fuel <;> (unfold typeClass; qin_go)
@[quiet] theorem qin_jErased fuel P : QIn s₀ F₀ P₀ F₀ P₀ (jErased fuel P) := by
  cases fuel <;> (unfold jErased; qin_go)
@[quiet] theorem qin_kindOf fuel B : QIn s₀ F₀ P₀ F₀ P₀ (kindOf fuel B) := by
  cases fuel <;> (unfold kindOf; qin_go)
@[quiet] theorem qin_declKind fuel piTy : QIn s₀ F₀ P₀ F₀ P₀ (declKind fuel piTy) := by
  cases fuel <;> (unfold declKind; qin_go)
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

@[quiet] theorem qin_freshAbsR fuel T : QIn s₀ F₀ P₀ F₀ P₀ (freshAbsR fuel T) := by
  cases fuel with
  | zero => unfold freshAbsR; qin_go
  | succ n =>
    unfold freshAbsR
    exact qin_bind_ret (qin_valTypeDecl _ _) (retK_valTypeDecl n T) fun d hd => qin_freshAbs T d
@[quiet] theorem qin_absOf fuel T : QIn s₀ F₀ P₀ F₀ P₀ (absOf fuel T) := by
  cases fuel <;> (unfold absOf; qin_go)
@[quiet] theorem qin_absAt fuel d T : QIn s₀ F₀ P₀ F₀ P₀ (absAt fuel d T) := by
  cases fuel <;> (unfold absAt; qin_go)
@[quiet] theorem qin_genericValue fuel T d : QIn s₀ F₀ P₀ F₀ P₀ (genericValue fuel T d) := by
  cases fuel <;> (unfold genericValue; qin_go)
@[quiet] theorem qin_jdGrain fuel m : QIn s₀ F₀ P₀ F₀ P₀ (jdGrain fuel m) := by
  cases fuel <;> (unfold jdGrain; qin_go)
@[quiet] theorem qin_jdFns fuel sc t acc : QIn s₀ F₀ P₀ F₀ P₀ (jdFns fuel sc t acc) := by
  cases fuel <;> (unfold jdFns; qin_go)

/-- The join's syntactic readers, at one fuel. -/
structure JdTemps (n : Nat) : Prop where
  jdMoves : ∀ sc al t acc s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (jdMoves n sc al t acc)
  jdMovesList : ∀ sc al ts acc s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (jdMovesList n sc al ts acc)
  jdMatch : ∀ sc al t arms acc s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (jdMatch n sc al t arms acc)
  jdAssigns : ∀ sc t acc s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (jdAssigns n sc t acc)
  jdAssignsList : ∀ sc ts acc s₀ F₀ P₀, QIn s₀ F₀ P₀ F₀ P₀ (jdAssignsList n sc ts acc)

theorem jdTemps : ∀ n, JdTemps n
  | 0 => by
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; qin_go) | (unfold Ochr.jdMatch; qin_go) | (unfold Ochr.jdAssigns; qin_go)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; qin_go))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; qin_go))
  | n + 1 => by
    have ih := jdTemps n
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; qin_go ih) | (unfold Ochr.jdMatch; qin_go ih) | (unfold Ochr.jdAssigns; qin_go ih)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; qin_go ih))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; qin_go ih))

@[quiet] theorem qin_jdMoves fuel sc al t acc : QIn s₀ F₀ P₀ F₀ P₀ (jdMoves fuel sc al t acc) := (jdTemps fuel).jdMoves sc al t acc _ _ _
@[quiet] theorem qin_jdMovesList fuel sc al ts acc : QIn s₀ F₀ P₀ F₀ P₀ (jdMovesList fuel sc al ts acc) :=
  (jdTemps fuel).jdMovesList sc al ts acc _ _ _
@[quiet] theorem qin_jdMatch fuel sc al t arms acc : QIn s₀ F₀ P₀ F₀ P₀ (jdMatch fuel sc al t arms acc) :=
  (jdTemps fuel).jdMatch sc al t arms acc _ _ _
@[quiet] theorem qin_jdAssigns fuel sc t acc : QIn s₀ F₀ P₀ F₀ P₀ (jdAssigns fuel sc t acc) := (jdTemps fuel).jdAssigns sc t acc _ _ _
@[quiet] theorem qin_jdAssignsList fuel sc ts acc : QIn s₀ F₀ P₀ F₀ P₀ (jdAssignsList fuel sc ts acc) :=
  (jdTemps fuel).jdAssignsList sc ts acc _ _ _

@[quiet] theorem qin_typeState fuel t : QIn s₀ F₀ P₀ F₀ P₀ (typeState fuel t) := by
  cases fuel with
  | zero => unfold typeState; qin_go
  | succ n => have ih : JdTemps n := jdTemps n; unfold typeState; qin_go ih

end Ochr.Meaning.Steps.Machine.Quiet
