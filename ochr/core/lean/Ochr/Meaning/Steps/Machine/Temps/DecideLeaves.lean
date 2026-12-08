import Ochr.Meaning.Steps.Machine.Temps.EnvLeaves
import Ochr.Meaning.Steps.Machine.DecideLeaves

/-!
# `TIn` for the decision procedures (lead53, docs/31 D308; ported from `DecideLeaves.lean`) (`Decide.lean`)

The functions `Slice.decideKeep` covers keep the state, so they keep the tables. The others of
`Decide.lean`'s block the machine calls (`pushCaps` writes a frame; `freshAbsR`, `absOf`,
`absAt`, `genericValue` make unknowns) and the join's syntactic readers (`jdMoves`, `jdAssigns`)
are walked here, by induction on the fuel where they recur.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

variable {s₀ : MState} {F₀ P₀ : List Nat}

section keep
variable (fuel : Nat)
@[temps] theorem tin_placeDecl sc p : TIn s₀ F₀ P₀ F₀ P₀ (placeDecl fuel sc p) := tin_of_keep ((decideKeep fuel).1 sc p)
@[temps] theorem tin_fieldAt r n c i : TIn s₀ F₀ P₀ F₀ P₀ (fieldAt fuel r n c i) :=
  tin_of_keep ((decideKeep fuel).2.1 r n c i)
@[temps] theorem tin_fieldDecl d args c i : TIn s₀ F₀ P₀ F₀ P₀ (fieldDecl fuel d args c i) :=
  tin_of_keep ((decideKeep fuel).2.2.1 d args c i)
@[temps] theorem tin_declCopy r : TIn s₀ F₀ P₀ F₀ P₀ (declCopy fuel r) := tin_of_keep ((decideKeep fuel).2.2.2.1 r)
@[temps] theorem tin_callDecl F as sc ns : TIn s₀ F₀ P₀ F₀ P₀ (callDecl fuel F as sc ns) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.1 F as sc ns)
@[temps] theorem tin_closedTypeDecl T : TIn s₀ F₀ P₀ F₀ P₀ (closedTypeDecl fuel T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.1 T)
@[temps] theorem tin_sortOf T : TIn s₀ F₀ P₀ F₀ P₀ (sortOf fuel T) := tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.1 T)
@[temps] theorem tin_declSort sc ns T : TIn s₀ F₀ P₀ F₀ P₀ (declSort fuel sc ns T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.1 sc ns T)
@[temps] theorem tin_declOf chk sc ns t : TIn s₀ F₀ P₀ F₀ P₀ (declOf fuel chk sc ns t) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.1 chk sc ns t)
@[temps] theorem tin_typeDecl chk sc ns T vis tsc : TIn s₀ F₀ P₀ F₀ P₀ (typeDecl fuel chk sc ns T vis tsc) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.1 chk sc ns T vis tsc)
@[temps] theorem tin_typePos chk sc ns T : TIn s₀ F₀ P₀ F₀ P₀ (typePos fuel chk sc ns T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns T)
@[temps] theorem tin_telescope chk sc ns hs ds : TIn s₀ F₀ P₀ F₀ P₀ (telescope fuel chk sc ns hs ds) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns hs ds)
@[temps] theorem tin_valueDecl v : TIn s₀ F₀ P₀ F₀ P₀ (valueDecl fuel v) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v)
@[temps] theorem tin_valTypeDecl T : TIn s₀ F₀ P₀ F₀ P₀ (valTypeDecl fuel T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[temps] theorem tin_isPropV T : TIn s₀ F₀ P₀ F₀ P₀ (isPropV fuel T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T)
@[temps] theorem tin_fnClass T : TIn s₀ F₀ P₀ F₀ P₀ (fnClass fuel T) :=
  tin_of_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T)
end keep

@[temps] theorem tin_liveDecl i : TIn s₀ F₀ P₀ F₀ P₀ (liveDecl i) := tin_of_keep (keep_liveDecl i)
@[temps] theorem tin_absReading σ : TIn s₀ F₀ P₀ F₀ P₀ (absReading σ) := tin_of_keep (keep_absReading σ)
@[temps] theorem tin_capReadings cs rd : TIn s₀ F₀ P₀ F₀ P₀ (capReadings cs rd) := tin_of_keep (keep_capReadings cs rd)
@[temps] theorem tin_fieldTermIsProp d FT : TIn s₀ F₀ P₀ F₀ P₀ (fieldTermIsProp d FT) :=
  tin_of_keep (keep_fieldTermIsProp d FT)
@[temps] theorem tin_fieldIsProof g : TIn s₀ F₀ P₀ F₀ P₀ (fieldIsProof g) := tin_of_keep (keep_fieldIsProof g)
@[temps] theorem tin_ctorIsProof ty : TIn s₀ F₀ P₀ F₀ P₀ (ctorIsProof ty) := tin_of_keep (keep_ctorIsProof ty)
@[temps] theorem tin_preFlags t d : TIn s₀ F₀ P₀ F₀ P₀ (preFlags t d) := tin_of_keep (keep_preFlags t d)
@[temps] theorem tin_refineDecl d : TIn s₀ F₀ P₀ F₀ P₀ (refineDecl d) := tin_of_keep (keep_refineDecl d)
@[temps] theorem tin_sealedSort? t : TIn s₀ F₀ P₀ F₀ P₀ (sealedSort? t) := tin_of_keep (keep_sealedSort t)
@[temps] theorem tin_largeElim d : TIn s₀ F₀ P₀ F₀ P₀ (largeElim d) := by unfold largeElim; tin_go
@[temps] theorem tin_byTypeMatch ty arms : TIn s₀ F₀ P₀ F₀ P₀ (byTypeMatch ty arms) := by unfold byTypeMatch; tin_go

@[temps] theorem tin_sortOf? fuel T : TIn s₀ F₀ P₀ F₀ P₀ (sortOf? fuel T) := by
  cases fuel <;> (unfold sortOf?; tin_go)
@[temps] theorem tin_isBorrowable fuel T : TIn s₀ F₀ P₀ F₀ P₀ (isBorrowable fuel T) := by
  cases fuel <;> (unfold isBorrowable; tin_go)
@[temps] theorem tin_paramDecls fuel cs rd hs ds c : TIn s₀ F₀ P₀ F₀ P₀ (Ochr.paramDecls fuel cs rd hs ds c) := by
  cases fuel <;> (unfold Ochr.paramDecls; tin_go)
@[temps] theorem tin_inferablePos fuel d i : TIn s₀ F₀ P₀ F₀ P₀ (inferablePos fuel d i) := by
  cases fuel <;> (unfold inferablePos; tin_go)
@[temps] theorem tin_inferFrom fuel FT : TIn s₀ F₀ P₀ F₀ P₀ (inferFrom fuel FT) := by
  induction fuel generalizing FT with
  | zero => unfold inferFrom; tin_go
  | succ n ih => unfold inferFrom; tin_go
@[temps] theorem tin_fieldIsLeaf fuel d c i : TIn s₀ F₀ P₀ F₀ P₀ (fieldIsLeaf fuel d c i) := by
  cases fuel <;> (unfold fieldIsLeaf; tin_go)
-- D165 (merged by mc5): which fields a write blanks, read from the declarations
@[temps] theorem tin_invalidated fuel p : TIn s₀ F₀ P₀ F₀ P₀ (invalidated fuel p) := by
  unfold invalidated; tin_go
@[temps] theorem tin_stmtArgInPlace fuel a : TIn s₀ F₀ P₀ F₀ P₀ (stmtArgInPlace fuel a) := by
  unfold stmtArgInPlace; tin_go
@[temps] theorem tin_pushCaps fuel cs rd : TIn s₀ F₀ P₀ F₀ P₀ (pushCaps fuel cs rd) := by
  cases fuel <;> (unfold pushCaps; tin_go)
@[temps] theorem tin_paramFlags fuel cs rd ds : TIn s₀ F₀ P₀ F₀ P₀ (paramFlags fuel cs rd ds) := by
  cases fuel <;> (unfold paramFlags; tin_go)
@[temps] theorem tin_leafProof fuel t v : TIn s₀ F₀ P₀ F₀ P₀ (leafProof fuel t v) := by
  induction fuel generalizing t v with
  | zero => unfold leafProof; tin_go
  | succ n ih => unfold leafProof; tin_go
@[temps] theorem tin_typeClass fuel T : TIn s₀ F₀ P₀ F₀ P₀ (typeClass fuel T) := by
  cases fuel <;> (unfold typeClass; tin_go)
@[temps] theorem tin_jErased fuel P : TIn s₀ F₀ P₀ F₀ P₀ (jErased fuel P) := by
  cases fuel <;> (unfold jErased; tin_go)
@[temps] theorem tin_kindOf fuel B : TIn s₀ F₀ P₀ F₀ P₀ (kindOf fuel B) := by
  cases fuel <;> (unfold kindOf; tin_go)
@[temps] theorem tin_declKind fuel piTy : TIn s₀ F₀ P₀ F₀ P₀ (declKind fuel piTy) := by
  cases fuel <;> (unfold declKind; tin_go)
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

@[temps] theorem tin_freshAbsR fuel T : TIn s₀ F₀ P₀ F₀ P₀ (freshAbsR fuel T) := by
  cases fuel with
  | zero => unfold freshAbsR; tin_go
  | succ n =>
    unfold freshAbsR
    exact tin_bind_ret (tin_valTypeDecl _ _) (retK_valTypeDecl n T) fun d hd => tin_freshAbs T d
@[temps] theorem tin_absOf fuel T : TIn s₀ F₀ P₀ F₀ P₀ (absOf fuel T) := by
  cases fuel <;> (unfold absOf; tin_go)
@[temps] theorem tin_absAt fuel d T : TIn s₀ F₀ P₀ F₀ P₀ (absAt fuel d T) := by
  cases fuel <;> (unfold absAt; tin_go)
@[temps] theorem tin_genericValue fuel T d : TIn s₀ F₀ P₀ F₀ P₀ (genericValue fuel T d) := by
  cases fuel <;> (unfold genericValue; tin_go)
@[temps] theorem tin_jdGrain fuel m : TIn s₀ F₀ P₀ F₀ P₀ (jdGrain fuel m) := by
  cases fuel <;> (unfold jdGrain; tin_go)
@[temps] theorem tin_jdFns fuel sc t acc : TIn s₀ F₀ P₀ F₀ P₀ (jdFns fuel sc t acc) := by
  cases fuel <;> (unfold jdFns; tin_go)

/-- The join's syntactic readers, at one fuel. -/
structure JdTemps (n : Nat) : Prop where
  jdMoves : ∀ sc al t acc s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (jdMoves n sc al t acc)
  jdMovesList : ∀ sc al ts acc s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (jdMovesList n sc al ts acc)
  jdMatch : ∀ sc al t arms acc s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (jdMatch n sc al t arms acc)
  jdAssigns : ∀ sc t acc s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (jdAssigns n sc t acc)
  jdAssignsList : ∀ sc ts acc s₀ F₀ P₀, TIn s₀ F₀ P₀ F₀ P₀ (jdAssignsList n sc ts acc)

theorem jdTemps : ∀ n, JdTemps n
  | 0 => by
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; tin_go) | (unfold Ochr.jdMatch; tin_go) | (unfold Ochr.jdAssigns; tin_go)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; tin_go))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; tin_go))
  | n + 1 => by
    have ih := jdTemps n
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; tin_go ih) | (unfold Ochr.jdMatch; tin_go ih) | (unfold Ochr.jdAssigns; tin_go ih)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; tin_go ih))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; tin_go ih))

@[temps] theorem tin_jdMoves fuel sc al t acc : TIn s₀ F₀ P₀ F₀ P₀ (jdMoves fuel sc al t acc) := (jdTemps fuel).jdMoves sc al t acc _ _ _
@[temps] theorem tin_jdMovesList fuel sc al ts acc : TIn s₀ F₀ P₀ F₀ P₀ (jdMovesList fuel sc al ts acc) :=
  (jdTemps fuel).jdMovesList sc al ts acc _ _ _
@[temps] theorem tin_jdMatch fuel sc al t arms acc : TIn s₀ F₀ P₀ F₀ P₀ (jdMatch fuel sc al t arms acc) :=
  (jdTemps fuel).jdMatch sc al t arms acc _ _ _
@[temps] theorem tin_jdAssigns fuel sc t acc : TIn s₀ F₀ P₀ F₀ P₀ (jdAssigns fuel sc t acc) := (jdTemps fuel).jdAssigns sc t acc _ _ _
@[temps] theorem tin_jdAssignsList fuel sc ts acc : TIn s₀ F₀ P₀ F₀ P₀ (jdAssignsList fuel sc ts acc) :=
  (jdTemps fuel).jdAssignsList sc ts acc _ _ _

@[temps] theorem tin_typeState fuel t : TIn s₀ F₀ P₀ F₀ P₀ (typeState fuel t) := by
  cases fuel with
  | zero => unfold typeState; tin_go
  | succ n => have ih : JdTemps n := jdTemps n; unfold typeState; tin_go ih

end Ochr.Meaning.Steps.Machine
