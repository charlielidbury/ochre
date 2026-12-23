import Ochr.Meaning.RunCongr
import Ochr.Meaning.UpdAtOld

/-!
# A sound value (`VOk`) and a sound text (`TOk`): the DEFINITIONS (lead126: split off `Strict/VOk.lean`)

The definitions only, importing no more than the reference (`RunCongr`: `meanV`, `runT`, `valT`), so that the
simulation relation (`Steps/Statements.lean`'s `Rel`, below `Strict/Fund.lean` in the import order) can state that the
values a checker state holds are sound (`Rel.vok`). The design and its history are in `Strict/VOk.lean`'s module doc;
the theorems are there and in `Strict/VOkCongr.lean`. `CloGood` reads the reference's `ValGood` (`Run.lean`), which
`Strict/Good.lean`'s `GoodRes` is by definition (`goodRes_iff_valGood`, `Iff.rfl`).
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

/-- **An embedded value that is a block head** (lead140, 19 December): a closure whose captures and code are a
`BlockHead`. The step at an embedded value at a type-checking run (`stepVal_of3`) is restricted, openly, to values that
are NOT this (the orchestrator's ruling: the reference never means a block head well, row 238). -/
def BlockHeadV (w : Value) : Prop := ∃ cs t rd, w = .clo cs t rd ∧ BlockHead cs t

/-- **A block's function type** (lead170, 23 December; the orchestrator's ruling (4), from lead168's finding 1): the
type-level copy of `BlockHead`, the Π-type the checker gives a block head (`valType?`'s closure clause: the captures and
the code's binders and codomain, `Π(…). uncheckedBlockType`), stored as a deferred type (a `let` bound to a call of the
block), as the head temporary's type, and as the type the head's `fix` returns. The checker reads no sort for it (the
codomain is a placeholder), and `VOk`'s closure clause exempts the head itself (`CloOk`'s block-head case), so nothing
makes it mean a type: `TyOk` exempts it as `VOk` exempts the head. NARROWER than `BlockHead` by one disjunct, on
measurement (lead170, TS01b): `BlockHead`'s third case, a codomain that is an embedded value `.val B` (a TYPED block's
type, `closeBlock`'s `some B`), is NOT exempt: such a Π's codomain is the block's declared type, which the checker reads
(TS01 tested 1,574 of them, none failing), and the form `.tPi [] (.pi _ _ (.val B)) _` is not particular to blocks (any
capture-free Π whose codomain term is an embedded value has it). Only the placeholder codomains are exempt: the term
`uncheckedBlockType` (1,801 stored, every one failing the shadow) and `&uncheckedBlockType` (128, which the shadow passed
only because `sortOf?` reads `&_` as a sort without reading inside; their codomain means no type either). It shares
`BlockHead`'s limit (lead126: an untyped block whose reading is the unit type gets the codomain `Term.unit`). -/
def BlockPi (T : Value) : Prop :=
  ∃ hs ds c rd, T = .tPi [] (.pi hs ds c) rd ∧
    (c = .prim "uncheckedBlockType" [] ∨ c.refBody = .prim "uncheckedBlockType" [])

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
      some ((v, R), s') → ValGood K.dm.read (v, R)

/-- **A closure's code is a function** (lead158; the orchestrator's ruling (D) of 22 December): a `fix` term. Asked of
EVERY closure, at the `.clo` clause, beside its meaning (`CloOk`), so that the block heads (whose `BlockHead` already
names a `fix`) and the ordinary closures (whose `CloPiOk` read the code only where it was a `fix`) meet the same test.
EXCLUDES lead157's state (D): `.clo [] (.val 0) []`, a "closure" whose code is not a function: the checker gives it no
type (`valType?` reads a closure's type off its `fix` code) and the reference gives it its code's run type. Every
closure the checker builds is made by [Close] from a `fix` term (or by `closeBlock`, from one). -/
def FixCode (t : Term) : Prop := ∃ self hs ds c dec body, t = .fix self hs ds c dec body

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

/-- **A constructor value's written parameters are members of their declared types** (lead142, the orchestrator's
ruling (R1) of 19 December: asked at EVERY reading, the form lead141's `CloseOk` had): where the declaration is found
and the parameters are written, `paramsOk` at their meanings. A field write never rewrites a value's own written
parameters (`vok_updAt`); a value built by a type-checking run has them checked or solved. EXCLUDES lead141's
`Option(0).none` (open-sound before, a member of `Option` at `recOf Option [0]`, yet `0` is no type). -/
def PsOk (ty : String) (ps : List Value) : Prop :=
  ∀ d, K.Γ.find? (·.name == ty) = some d → WrittenPs K ty ps → paramsOk K.dm d (meanParams K ρ ψ d 0 [] ps)

end

/-- **A constructor's declaration is `Prop`-sorted** (found, sort 0): its constructor values MEAN the proof token
(`meanV`'s `if d.sort == 0 then .proof`), whatever their fields. -/
def propInd (K : RunCtx) (ty : String) : Bool :=
  match K.Γ.find? (·.name == ty) with
  | some d => d.sort == 0
  | none => false

section
variable (K : RunCtx) (ρ : Assignment) (ψ : Future)

/-- **A Π-type value means a canonical code** (lead116's `PiCanon`: an UNSETTLED clause: no theorem that the reference
builds only canonical codes, and no counterexample). -/
def PiCanon (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) : Prop :=
  ∃ T : TyM, meanV K ρ ψ (.plain TyM.err) (.tPi cs t rd) = .ty T ∧ T.Canon

/-- **A borrow type's content is a type of data** (lead158; the orchestrator's ruling (A) of 22 December): the test the
reference's own STRICT formation of a borrow type makes (`Run.lean`'s `| .ref A` clause: `SM.strictS` at the result
`(TA, univ 1)`: `A`'s meaning `TA` a member of `Type₀`, whose carrier holds exactly the data codes of level 1), asked of
the value `A`'s meaning. EXCLUDES lead157's state (A): `&(0 = 0)`, whose content is a proposition (level 0): the checker
gives every `&A` sort 1, the reference `A`'s own universe (`Prop`); and `&Prop`, `&Type` (level 2). Every borrow type
the checker builds is formed where `sortOf? A = some 1` (`isBorrowable`). -/
def RefOk (A : Value) : Prop := meanV K ρ ψ (.plain TyM.err) A ∈ₛ[K.dm.read] TyM.univ 1

/-- **A type value means a type** (the orchestrator's ruling of 18 December, lead126; `OPEN.md` row 101): its meaning
is a canonical type that is NOT THE ERROR TYPE (`TyM.isErr`). At `D(ps)` that is: the declaration exists and the
parameters are members of their declared types (`paramsOk`, the reference's strict `.tind`); at `a = b : A`: `EqOk`
(the reference's strict `.eq`); at `&A`, asked of `A` (the reference's strict `.ref`: `A`'s meaning a member of
`Sort 1`, which the error type is not). EXCLUDES lead125's `.tEq .tNat .tUnit .tUnit` (`SortLevelG`, row 101). -/
def MeansTy (v : Value) : Prop :=
  ∃ T : TyM, meanV K ρ ψ (.plain TyM.err) v = .ty T ∧ T.Canon ∧ T.isErr = false

/-- A Π-type value that means a type means a canonical code (`VOk`'s `.tPi` clause asked `PiCanon` until lead161). -/
theorem MeansTy.piCanon {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} (h : MeansTy K ρ ψ (.tPi cs t rd)) :
    PiCanon K ρ ψ cs t rd :=
  let ⟨T, h1, h2, _⟩ := h; ⟨T, h1, h2⟩

mutual
/-- **A sound value** (lead116 §1.2; lead117). By kind:
- `0`, `()`, the type formers `Nat`/`Unit`, a universe, `⊥`, `⋆`, a loan, a global: nothing (`⋆`'s soundness is where it
  sits, lead116's `TokOk`; a global's is the context's, `FundCtx.globals`; a loan's is the typed future's).
- a successor: its predecessor sound, and, closed, its meaning a number (excludes a successor chain ending in a
  non-number). OPEN, no number is asked (lead126: the design asked it at both readings, which does not survive Lean: the
  checker's split on `S` moves the predecessor out of the scrutinee's binding, `ColumnPSplit`'s `[.proj 0]` write,
  leaving `S(⊥)`, which means no number; as at a constructor value, the open reading asks only the parts).
- an unknown: `ρ σ` a member of `K.Δ σ` (`TypedAt`'s membership, as a value fact).
- a borrow, a static loan: the content sound at the same reading.
- a constructor value: parameters sound (closed), and, at EVERY reading, its written parameters members of their
  declared types (`PsOk`, lead142's (R1)); fields sound (at `cl`; OPEN at every reading for a `Prop`-sorted
  declaration (`propInd`), whose value means the proof token: nothing reads its fields through its meaning (R2)); and,
  with written parameters, a member of its own type (`IndOk`), asked closed, and at EVERY reading for a `Prop`-sorted
  declaration (there `IndOk` is its proposition's truth, which reads neither the fields nor the reading, and which the
  meaning `⋆` never gives back: lead142's (R2'), the same principle). The closed reading asks, beyond the open one, only
  what membership of the meaning gives back (`vok_close`).
- `&A`: `A` sound and meaning a type (`MeansTy`: canonical, not the error type; excludes lead109's `&0`), and a type
  of data (`RefOk`, lead158: the reference's strict `.ref` test; excludes lead157's `&(0 = 0)`).
- `a = b : A`, `D(ā)`: their values sound, and the value means a type (`MeansTy`, lead126: excludes an ill-formed type
  value whose meaning is the error type: `EqOk` or `paramsOk` failing).
- a Π-type value: captures and recorded types sound, code sound, captures members of their recorded types, and the
  value means a type (`MeansTy`, as the other type formers' clauses ask: canonical and NOT the error type; lead161, the
  orchestrator's ruling R3 of 22 December; was `PiCanon`, which admits the error type: lead160's state (P) at level 4,
  where `piTyAt` is `err`). `PiCanon` follows (`MeansTy.piCanon`).
- a closure: captures, recorded types and code sound, the code a `fix` (`FixCode`, lead158: excludes lead157's
  `.clo [] (.val 0) []`), and `CloOk` (a block head, or the code runs to a member of
  its type and the meaning is in the recorded Π).
- a sealed program: its text sound, its tails hint-free, and `SealedOk` (its run succeeds whole in its own type). -/
def VOk (cl : Bool) : Value → Prop
  | .zero | .unit | .tNat | .tUnit | .sort _ | .bot | .proof | .loan _ | .gfn _ => True
  | .succ w => VOk cl w ∧ (cl = true → meanV K ρ ψ (.plain TyM.nat) (.succ w) ∈ₛ[K.dm.read] TyM.nat)
  | .abs σ => ρ σ ∈ₛ[K.dm.read] (K.Δ σ).m
  | .borrow _ w => VOk cl w
  | .gloan _ w => VOk cl w
  | .ind ty c h ps fs => VOkL true ps ∧ VOkL (cl && !propInd K ty) fs ∧
      ((cl || propInd K ty) = true → IndOk K ρ ψ ty c h ps fs) ∧ PsOk K ρ ψ ty ps
  | .tRef A => VOk true A ∧ MeansTy K ρ ψ A ∧ RefOk K ρ ψ A
  | .tEq A a b => VOk true A ∧ VOk true a ∧ VOk true b ∧ MeansTy K ρ ψ (.tEq A a b)
  | .tInd n ps => VOkL true ps ∧ MeansTy K ρ ψ (.tInd n ps)
  | .tPi cs t rd => VOkL true cs ∧ VOkRd rd ∧ TOk t ∧
      CapsOk K.dm.read (capsVals K ρ ψ cs) (capsTys K ρ ψ rd) ∧ MeansTy K ρ ψ (.tPi cs t rd)
  | .clo cs t rd => VOkL true cs ∧ VOkRd rd ∧ TOk t ∧ FixCode t ∧ CloOk K ρ ψ cs t rd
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

/-- **A type value is SOUND** (lead167's design (S1), §1.3; lead168: DEFINITION ONLY, MEASURED FIRST by Sweep's TS01,
`OPEN.md`; no statement reads it yet): closed-sound, and it means a canonical type that is not `err` (`MeansTy`), or it
is the model's missing universe (`Type₂` and above: the checker's type of a level-2 type value, `.sort 3`, lead167's
(E1)). `VOk` alone does not say "means a type" at `.sort l`, an atom, `.abs σ` or `.sealed t`.
THE BLOCK CASE (lead170, 23 December; the orchestrator's ruling (4), lead168's finding 1, 1,801 stored types of 9
programs): an UNTYPED block's function type (`BlockPi`: its codomain the placeholder) is exempt, the type-level copy of `VOk`'s block-head exemption; as first
written `TyOk` was false at every such stored type (its codomain means no type). -/
def TyOk (T : Value) : Prop :=
  BlockPi T ∨ (VOk K ρ ψ true T ∧ (MeansTy K ρ ψ T ∨ ∃ l, T = .sort l ∧ 3 ≤ l))

end

/-! ### A write at a path, at the open reading (lead126, lead127) -/

section
variable {K : RunCtx} {ρ : Assignment} {ψ : Future}

theorem vokL_getElem? {cl : Bool} : ∀ {vs : List Value} {i : Nat} {u : Value}, VOkL K ρ ψ cl vs → vs[i]? = some u →
    VOk K ρ ψ cl u
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, u, hv, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact hv.1
  | v :: vs, i + 1, u, hv, h => by simp only [List.getElem?_cons_succ] at h; exact vokL_getElem? hv.2 h

theorem vokL_set {cl : Bool} {u : Value} (hu : VOk K ρ ψ cl u) : ∀ {vs : List Value} (i : Nat), VOkL K ρ ψ cl vs →
    VOkL K ρ ψ cl (vs.set i u)
  | [], _, _ => by simp [VOkL]
  | v :: vs, 0, hv => by simp only [List.set_cons_zero, VOkL]; exact ⟨hu, hv.2⟩
  | v :: vs, i + 1, hv => by simp only [List.set_cons_succ, VOkL]; exact ⟨hv.1, vokL_set hu i hv.2⟩

/-- A `Prop`-sorted constructor value means the same whatever its fields (the proof token). -/
theorem meanV_ind_prop {ty : String} {c : Nat} {h : Hint} {ps fs fs' : List Value} {H : TyS}
    (hp : propInd K ty = true) :
    meanV K ρ ψ H (.ind ty c h ps fs') = meanV K ρ ψ H (.ind ty c h ps fs) := by
  unfold propInd at hp
  rw [meanV, meanV]
  cases hd : K.Γ.find? (·.name == ty) with
  | none => simp [hd] at hp
  | some d =>
    rw [hd] at hp
    simp only [hp, ↓reduceIte]

/-- **`IndOk` of a `Prop`-sorted constructor value does not read its fields** (lead142, (R2')). -/
theorem indOk_prop_fields {ty : String} {c : Nat} {h : Hint} {ps fs fs' : List Value}
    (hp : propInd K ty = true) (hi : IndOk K ρ ψ ty c h ps fs) : IndOk K ρ ψ ty c h ps fs' := by
  intro hw H
  rw [meanV_ind_prop (fs := fs) hp]
  exact hi hw H

/-- A write at a path that matches no shape fails (`updAt_old_other`, at concrete shapes). -/
local macro "updAt_none" h:ident : tactic =>
  `(tactic| (rw [Value.updAt_old_other _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at $h:ident;
             cases $h:ident))

/-- **A write at a path keeps a binding's content sound at the open reading** (lead126, finished by lead127; PROVED):
where the update `f` keeps a sub-value sound (open), the content after the write at any path is sound (open). The open
reading asks nothing of the constructor values and numbers around the written position (no `IndOk`, no number). One
lemma for a move (`f` writes `⊥`, sound) and a write (`f` writes a sound value). By the old equations (`updAt_old`),
not by functional induction on `Value.updAtWF` (whose generated match lemmas collide with `Steps/DropOneAsm.lean`'s on
import); every shape enumerated, so that no catch-all arm needs the earlier arms' failure. -/
theorem vok_updAt {f : Value → Value} (hf : ∀ w, VOk K ρ ψ false w → VOk K ρ ψ false (f w)) :
    ∀ (ss : List Step) (v v' : Value), VOk K ρ ψ false v → Value.updAt f ss v = some v' → VOk K ρ ψ false v'
  | [], v, v', hv, h => by rw [Value.updAt_old_nil] at h; cases h; exact hf v hv
  | s :: ss, .gloan l w, v', hv, h => by
    rw [Value.updAt_old_gloan f _ l w (fun e => by cases e)] at h
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [VOk] at hv ⊢; exact vok_updAt hf (s :: ss) w w' hv hw
  | .deref :: ss, .borrow l w, v', hv, h => by
    rw [Value.updAt_old_deref] at h
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [VOk] at hv ⊢; exact vok_updAt hf ss w w' hv hw
  | .proj 0 :: ss, .succ w, v', hv, h => by
    rw [Value.updAt_old_succ] at h
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [VOk] at hv ⊢; exact ⟨vok_updAt hf ss w w' hv.1 hw, fun e => by cases e⟩
  | .proj i :: ss, .ind t 0 hd ps fs, v', hv, h => by
    rw [Value.updAt_old_proj] at h
    cases hu : fs[i]? with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [VOk] at hv ⊢
      exact ⟨hv.1, vokL_set (vok_updAt hf ss u u' (vokL_getElem? hv.2.1 hu) hu') i hv.2.1,
        fun e => indOk_prop_fields e (hv.2.2.1 e), hv.2.2.2⟩
  | .field g :: ss, .ind t c hd ps fs, v', hv, h => by
    rw [Value.updAt_old_field] at h
    by_cases hc : (t == g.ty && c == g.ctor) = true
    · rw [if_pos hc] at h
      cases hu : fs[g.idx]? with
      | none => rw [hu] at h; cases h
      | some u =>
        rw [hu] at h
        obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [VOk] at hv ⊢
        exact ⟨hv.1, vokL_set (vok_updAt hf ss u u' (vokL_getElem? hv.2.1 hu) hu') g.idx hv.2.1,
          fun e => indOk_prop_fields e (hv.2.2.1 e), hv.2.2.2⟩
    · rw [if_neg hc] at h; cases h
  | .proj _ :: _, .borrow _ _, _, _, h | .field _ :: _, .borrow _ _, _, _, h
  | .proj (_ + 1) :: _, .succ _, _, _, h | .deref :: _, .succ _, _, _, h | .field _ :: _, .succ _, _, _, h
  | .proj _ :: _, .ind _ (_ + 1) _ _ _, _, _, h | .deref :: _, .ind _ _ _ _ _, _, _, h
  | _ :: _, .zero, _, _, h | _ :: _, .unit, _, _, h | _ :: _, .tNat, _, _, h | _ :: _, .tUnit, _, _, h
  | _ :: _, .sort _, _, _, h | _ :: _, .bot, _, _, h | _ :: _, .proof, _, _, h | _ :: _, .loan _, _, _, h
  | _ :: _, .gfn _, _, _, h | _ :: _, .abs _, _, _, h | _ :: _, .tRef _, _, _, h | _ :: _, .tEq _ _ _, _, _, h
  | _ :: _, .tInd _ _, _, _, h | _ :: _, .tPi _ _ _, _, _, h | _ :: _, .clo _ _ _, _, _, h
  | _ :: _, .sealed _, _, _, h => by updAt_none h
termination_by ss v => (ss.length, sizeOf v)

end

end Ochr.Meaning.Strict
