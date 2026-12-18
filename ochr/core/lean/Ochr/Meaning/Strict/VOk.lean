import Ochr.Meaning.Strict.Fund
import Ochr.Meaning.Strict.Typed

/-!
# A sound value (`VOk`) and a sound text (`TOk`) (lead116's design, adopted; lead117 in Lean)

ONE semantic invariant on values: what a value MEANS to the reference (`meanV`, `valT`, `runT`, the model) is what every
type read off it says, recursively, and every text the reference RUNS out of it embeds only sound values. It reads no
checker state. It is meant to replace `ValsP` (the fundamental lemma at `.val v`, which is PARTIAL correctness at the
reference's own type: a value whose `.val` always fails meets it vacuously, so it could not give the success or the
agreement the step facts need). Attacks on paper (17 December) found several named facts false because nothing said
where a value came from: a closure whose recorded Π is false of its code, a sealed program whose run fails or
disagrees with its text, a constructor value with wrong written parameters. `VOk` excludes each (per clause below).

`cl` is the CLOSED reading: an embedded value, a text's values, a temporary's content are read `cl = true`; a binding's
content `cl = false` (a strong update may leave a held record open, which `SGood` already reads as open membership).

What did not survive Lean, against the design (lead116 §1.2), recorded where it is decided:
- `SealedOk` asks membership in the run's OWN type `R`, not in a model function `SealedTextTyM` of the text (not
  defined; the agreement of the checker's text type with `R` is `SealedTypeAgree`'s, a separate lemma), and it is stated
  at EVERY hint (equivalent given `tailHintFree`, by `runT_hintIndep`; simpler to use).
- `CloOk` asks, beside the Π-membership, that the code's run in the captures' frame SUCCEED with a non-`err` member of
  its own type (`CloRunOk`): the design got that goodness from `fund_fix` and a good captures' frame, a lemma not in
  the tree; it is the reference's own strictness at [Close], so its establishment is the same. At a block head
  (no captures; untyped, and since lead126 typed too) `CloOk` asks `CloGood` (the code's run good where it succeeds), not `True`: that is what
  `VOk → ValsP` needs there, and it follows from `fund_fix` once the empty frame is shown good.
- `VOk → ValsP` is FALSE at a label (`borrow`, `loan`, `gloan`): `valT` of a label is the HINT, so `ValsP` asks the
  content good at EVERY hint. No definition admitting labels at the closed reading repairs that, and the design needs
  them there (a temporary holds a borrow, a sealed fill holds loans). `VOk_valsP` takes the top atom label-free, as
  every value embedded in a running term is (`EmbOk`'s `labelAtom`).
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

section
variable (K : RunCtx) (ρ : Assignment) (ψ : Future)

/-- **A block head** (`closeBlock`, D183; lead124's finding (iii), lead126): a closure of no captures whose code is a
`fix` with the codomain `uncheckedBlockType` (an untyped block, D183) or an EMBEDDED type `.val B` (a typed block: by
the checker's own convention only `closeBlock` builds an embedded codomain; D142's `fnClass` reads `.val B` as "a stuck
block's function"). The reference never MEANS it (`SM.blockCall` runs its body term), so `VOk` asks nothing of its
meaning (`CloOk`'s left disjunct); what the body's run needs is the body's and codomain's soundness (`TOk`). The TYPED
head is carved out too (lead126): its arms are checked in the block's frame AT THE ACTUAL ARGUMENTS (Machine.lean's
`closeBlock`), so its meaning need not lie in its recorded Π at all arguments (lead124 §4(iii): a known-tag inner
match prunes an arm that is ill-typed at other arguments); the block's soundness lives on its sealed call
(`SealedOk` at the actual arguments).
NOT COVERED (lead126's finding): an untyped block whose reading is the unit type gets the codomain `Term.unit`
(`closeBlock`'s `| .unit => .unit`), which a user's closure of no captures returning `Unit` shares, so no shape test
separates the two: `VOk` still asks `CloRunOk ∧ CloPiOk` there. -/
def BlockHead (cs : List Value) (t : Term) : Prop :=
  cs = [] ∧ ∃ self hs ds c dec body, t = .fix self hs ds c dec body ∧
    (c = .prim "uncheckedBlockType" [] ∨ c.refBody = .prim "uncheckedBlockType" [] ∨ ∃ B, c = .val B)

/-- **A closure's code runs, in its captures' frame, to a member of its own type** (lead117; the reference's own
strictness at [Close], `closureAt`): the captures are members of their recorded types and the run succeeds with a value
that is not `err`, a member of the run's type. EXCLUDES lead109's closure (a capture no member of its recorded type:
its meaning is `err`). -/
def CloRunOk (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  CapsOk K.dm.read (capsVals K ρ ψ cs) (capsTys K ρ ψ rd) ∧
  ∃ (v : Sem) (R : TyS) (s' : SState),
    runT K ρ ψ false (.plain TyM.err) t (stateOf 0 (capsState (capsVals K ρ ψ cs) (capsTys K ρ ψ rd))) =
      some ((v, R), s') ∧ v ≠ .err ∧ v ∈ₛ[K.dm.read] R.m

/-- **A closure's meaning is a member of its recorded Π** (lead116's `CloOk`): the checker types a closure by its
recorded Π-type value `.tPi cs (.pi hs ds c) rd` (Machine.lean's [Close]; `funType?`); its meaning lies in what that
type value means. At an ERASED code (a proof, sort 0) this is the TRUTH of the Π's proposition (`⋆ ∈ₛ prop P ↔ P`):
EXCLUDES lead115's state for `ValAgreeG` (an embedded closure with an erased code and a false Π). -/
def CloPiOk (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  ∀ self hs ds c dec body, t = .fix self hs ds c dec body →
    meanV K ρ ψ (.plain TyM.err) (.clo cs t rd) ∈ₛ[K.dm.read] (Value.tyS K.dm K.M K.Γ ρ (.tPi cs (.pi hs ds c) rd)).m

/-- **A closure's code, where its run in the captures' frame succeeds, gives a good result** (partial correctness:
`fund_fix` at that frame; what that owes, at a block head, is that the captures' frame is good, a lemma not yet
in the tree: lead117, see the module doc). -/
def CloGood (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  ∀ (v : Sem) (R : TyS) (s' : SState),
    runT K ρ ψ false (.plain TyM.err) t (stateOf 0 (capsState (capsVals K ρ ψ cs) (capsTys K ρ ψ rd))) =
      some ((v, R), s') → GoodRes K.dm.read (v, R)

/-- **A closure is sound** (its meaning): a block head (untyped or typed) whose code's run is good where it succeeds, or its code
runs to a member of its own type and its meaning is a member of its recorded Π. -/
def CloOk (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  (BlockHead cs t ∧ CloGood K ρ ψ cs t rd) ∨ (CloRunOk K ρ ψ cs t rd ∧ CloPiOk K ρ ψ cs t rd)

/-- **A sealed program's run succeeds whole, in its own type** (lead116's `SealedOk`, restated: see the module doc):
at every hint, its text's run from the empty state succeeds with a whole value that is not `err`, a member of the
run's type. EXCLUDES lead109's sealed program (its run fails; the checker reads its type off its text, D182). -/
def SealedOk (t : Term) : Prop :=
  ∀ H : TyS, ∃ (v : Sem) (R : TyS) (s' : SState),
    runT K ρ ψ false H t (emptyState 0) = some ((v, R), s') ∧ v.whole ∧ v ≠ .err ∧ v ∈ₛ[K.dm.read] R.m

/-- **A constructor value's parameters are written** (or its declaration has none): its record is read off them, not
off the hint. -/
def WrittenPs (ty : String) (ps : List Value) : Prop :=
  ps ≠ [] ∨ ∀ d, K.Γ.find? (·.name == ty) = some d → d.params = []

/-- **A closed constructor value with written parameters is a member of its own type** (at every hint): its meaning is
not `err` and lies in `valT` (its declaration at its written parameters, `paramsOk`). EXCLUDES lead109's constructor
values (`Box.mk(())` with `Nat` written; a parameterless declaration's constructor with an ill-typed field). -/
def IndOk (ty : String) (c : Nat) (h : Hint) (ps fs : List Value) : Prop :=
  WrittenPs K ty ps → ∀ H : TyS,
    meanV K ρ ψ H (.ind ty c h ps fs) ≠ .err ∧
    meanV K ρ ψ H (.ind ty c h ps fs) ∈ₛ[K.dm.read] (valT K ρ ψ H (.ind ty c h ps fs)).m

end

section
variable (K : RunCtx) (ρ : Assignment) (ψ : Future)

/-- **A Π-type value means a canonical code** (lead116's `PiCanon`: an UNSETTLED clause: no theorem that the reference
builds only canonical codes, and no counterexample). -/
def PiCanon (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  ∃ T : TyM, meanV K ρ ψ (.plain TyM.err) (.tPi cs t rd) = .ty T ∧ T.Canon

/-- **A type value means a type** (the orchestrator's ruling of 18 December, lead126; `OPEN.md` row 101): its meaning
is a canonical type that is NOT THE ERROR TYPE (`TyM.isErr`). At `D(ps)` that is: the declaration exists and the
parameters are members of their declared types (`paramsOk`, the reference's strict `.tind`); at `a = b : A`: `EqOk`
(the reference's strict `.eq`); at `&A`, asked of `A` (the reference's strict `.ref`: `A`'s meaning a member of
`Sort 1`, which the error type is not). EXCLUDES lead125's `.tEq .tNat .tUnit .tUnit` (`SortLevelG`, row 101). -/
def MeansTy (v : Value) : Prop :=
  ∃ T : TyM, meanV K ρ ψ (.plain TyM.err) v = .ty T ∧ T.Canon ∧ T.isErr = false

mutual
/-- **A sound value** (lead116 §1.2; lead117). By kind:
- `0`, `()`, the type formers `Nat`/`Unit`, a universe, `⊥`, `⋆`, a loan, a global: nothing (`⋆`'s soundness is where it
  sits, lead116's `TokOk`; a global's is the context's, `FundCtx.globals`; a loan's is the typed future's).
- a successor: its predecessor sound, and its meaning a number (excludes a successor chain ending in a non-number).
- an unknown: `ρ σ` a member of `K.Δ σ` (`TypedAt`'s membership, as a value fact).
- a borrow, a static loan: the content sound at the same reading.
- a constructor value: parameters sound (closed), fields sound (at `cl`), and, closed with written parameters, a member
  of its own type (`IndOk`).
- `&A`: `A` sound and meaning a type (`MeansTy`: canonical, not the error type; excludes lead109's `&0`).
- `a = b : A`, `D(ā)`: their values sound, and the value means a type (`MeansTy`, lead126: excludes an ill-formed type
  value whose meaning is the error type: `EqOk` or `paramsOk` failing).
- a Π-type value: captures and recorded types sound, code sound, captures members of their recorded types, and its
  meaning a canonical code (`PiCanon`, unsettled).
- a closure: captures, recorded types and code sound, and `CloOk` (a block head, or the code runs to a member of
  its type and the meaning is in the recorded Π).
- a sealed program: its text sound, its tails hint-free, and `SealedOk` (its run succeeds whole in its own type). -/
def VOk (cl : Bool) : Value → Prop
  | .zero | .unit | .tNat | .tUnit | .sort _ | .bot | .proof | .loan _ | .gfn _ => True
  | .succ w => VOk cl w ∧ meanV K ρ ψ (.plain TyM.nat) (.succ w) ∈ₛ[K.dm.read] TyM.nat
  | .abs σ => ρ σ ∈ₛ[K.dm.read] (K.Δ σ).m
  | .borrow _ w => VOk cl w
  | .gloan _ w => VOk cl w
  | .ind ty c h ps fs => VOkL true ps ∧ VOkL cl fs ∧ (cl = true → IndOk K ρ ψ ty c h ps fs)
  | .tRef A => VOk true A ∧ MeansTy K ρ ψ A
  | .tEq A a b => VOk true A ∧ VOk true a ∧ VOk true b ∧ MeansTy K ρ ψ (.tEq A a b)
  | .tInd n ps => VOkL true ps ∧ MeansTy K ρ ψ (.tInd n ps)
  | .tPi cs t rd => VOkL true cs ∧ VOkRd rd ∧ TOk t ∧
      CapsOk K.dm.read (capsVals K ρ ψ cs) (capsTys K ρ ψ rd) ∧ PiCanon K ρ ψ cs t rd
  | .clo cs t rd => VOkL true cs ∧ VOkRd rd ∧ TOk t ∧ CloOk K ρ ψ cs t rd
  | .sealed t => TOk t ∧ t.tailHintFree K.Γ = true ∧ SealedOk K ρ ψ t
termination_by structural v => v

/-- Every value of the list sound, at `cl`. -/
def VOkL (cl : Bool) : List Value → Prop
  | [] => True
  | v :: vs => VOk cl v ∧ VOkL cl vs
termination_by structural vs => vs

/-- Every recorded type sound (closed). -/
def VOkRd : List (DeclInfo × Value) → Prop
  | [] => True
  | (_, v) :: rd => VOk true v ∧ VOkRd rd
termination_by structural rd => rd

/-- **A sound text**: `Term.valsOk (VOk K ρ ψ true)`, written out inside the block (`valsOk` is generic in its
predicate and cannot take `VOk` while it is being defined); `TOk_iff` below states the agreement. -/
def TOk : Term → Prop
  | .val v => VOk true v ∧ VOkSealed v
  | .assign _ t | .succ t | .ref t => TOk t
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => TOk t ∧ TOk u
  | .matchNat _ z s => TOk z ∧ TOk s
  | .pi _ ds c => TOkL ds ∧ TOk c
  | .fix _ _ ds c _ b => TOkL ds ∧ TOk c ∧ TOk b
  | .call f as _ => TOk f ∧ TOkL as
  | .eq a b c | .id a b c => TOk a ∧ TOk b ∧ TOk c
  | .prim _ as | .tind _ as => TOkL as
  | .ctor _ _ _ ps as => TOkL ps ∧ TOkL as
  | .matchInd _ _ arms => TOkArms arms
  | _ => True
termination_by structural t => t

/-- `Value.valsOkSealed (VOk K ρ ψ true)`, inside the block: a sealed block's head's body and codomain sound. -/
def VOkSealed : Value → Prop
  | .clo [] (.fix _ _ _ c none body) rd => if rd.isEmpty then True else TOk body ∧ TOk c
  | _ => True
termination_by structural v => v

def TOkL : List Term → Prop
  | [] => True
  | t :: ts => TOk t ∧ TOkL ts
termination_by structural ts => ts

def TOkArms : List (Hint × Term) → Prop
  | [] => True
  | (_, t) :: ts => TOk t ∧ TOkArms ts
termination_by structural ts => ts
end

end

/-- `ValsP` at a constructor value (a copy of `Steps/SealRerunVals.lean`'s `valsP_ind`, which `Strict/` does not
import): the `.val` clause is strict there. -/
theorem valsP_ind_local {K : RunCtx} {ρ : Assignment} {φ : Future} (ty : String) (c : Nat) (hd : Hint)
    (ps fs : List Value) : ValsP K ρ φ (.ind ty c hd ps fs) := by
  intro tl hint s s' r hs h
  rw [runT_val_def] at h
  have hr := strictVal_some h
  simp only [strictVal] at h
  split at h
  · cases h
  · unfold SM.strictS at h
    simp only [pure] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := hr
      exact ⟨.inl ‹_›, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩
    · cases h

/-- A value whose top is no label (`EmbOk`'s `labelAtom` at the top). -/
def LabelFree : Value → Prop
  | .borrow .. | .loan _ | .gloan .. => False
  | _ => True

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- The `.val` run's result, taken apart (`strictVal_some`), with the type's label dropped. -/
private theorem valsP_of_good {v : Value} (hg : ∀ hint s s' r, strictVal K.dm.read v
    (meanV K ρ φ hint v, { valT K ρ φ hint v with label := none }) s = some (r, s') →
    GoodRes K.dm.read (meanV K ρ φ hint v, { valT K ρ φ hint v with label := none })) : ValsP K ρ φ v := by
  intro tl hint s s' r hs h
  rw [runT_val_def] at h
  have hg' := hg hint s s' r h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  exact ⟨hg', (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **A sound value meets `ValsP`** (lead117; PROVED): the fundamental lemma at `.val v`, for a sound value whose top is
no label, given the context. Hence a sound label-free text meets `valsOk ValsP` and `fund_all` applies to it. At a label
it is FALSE whatever the definition (`valT` of a label is the hint): see the module doc. -/
theorem VOk_valsP (hc : FundCtx K) : ∀ {v : Value}, VOk K ρ φ true v → LabelFree v → ValsP K ρ φ v
  | .zero, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl ⟨0, rfl⟩
  | .unit, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl ⟨(), rfl⟩
  | .bot, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inr (.inl rfl)
  | .gfn n, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact (hc.globals n).1
  | .abs σ, hv, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl hv
  | .succ w, hv, _ => valsP_of_good fun hint _ _ _ _ => by
      have e : meanV K ρ φ hint (.succ w) = meanV K ρ φ (.plain TyM.nat) (.succ w) := by rw [meanV, meanV]
      rw [e]; exact .inl hv.2
  | .proof, _, _ | .tNat, _, _ | .tUnit, _, _ | .sort _, _, _ | .tRef _, _, _ | .tEq .., _, _ | .tInd .., _, _
  | .tPi .., _, _ | .sealed _, _, _ => valsP_of_tested rfl
  | .ind ty c hd ps fs, _, _ => valsP_ind_local ty c hd ps fs
  | .clo cs t rd, hv, _ => valsP_of_good fun hint s s' r h => by
      have hne : meanV K ρ φ hint (.clo cs t rd) ≠ .err := fun e => by
        simp only [strictVal] at h; rw [if_pos e] at h; cases h
      -- the code's run in the captures' frame, its value and type
      have key : ∃ (v : Sem) (R : TyS) (s₀ : SState), runT K ρ φ false (.plain TyM.err) t
          (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) = some ((v, R), s₀) ∧
          CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd) := by
        rw [meanV_clo'] at hne
        by_cases hcap : CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd)
        · rw [if_pos hcap] at hne
          cases hrun : runT K ρ φ false (.plain TyM.err) t
              (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) with
          | none => rw [hrun] at hne; exact absurd rfl hne
          | some x => obtain ⟨⟨v, R⟩, s₀⟩ := x; exact ⟨v, R, s₀, rfl, hcap⟩
        · rw [if_neg hcap] at hne; exact absurd rfl hne
      obtain ⟨v, R, s₀, hrun, hcap⟩ := key
      have hm : meanV K ρ φ hint (.clo cs t rd) = v := by rw [meanV_clo', if_pos hcap, hrun]
      have hT : valT K ρ φ hint (.clo cs t rd) = R := by simp only [valT, hrun]
      rw [hm, hT]
      rcases hv.2.2.2 with ⟨-, hgood⟩ | ⟨⟨-, v', R', s₁, hrun', -, hmem⟩, -⟩
      · exact hgood v R s₀ hrun
      · rw [hrun] at hrun'; cases hrun'; exact .inl hmem
  | .borrow .., _, hl | .loan _, _, hl | .gloan .., _, hl => hl.elim

end

end Ochr.Meaning.Strict
