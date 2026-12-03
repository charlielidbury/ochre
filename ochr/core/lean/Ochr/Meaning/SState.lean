import Ochr.Meaning.State
import Ochr.Meaning.Pi

/-!
# The semantic state the reference run acts on (docs/18 Def. "reference run", docs/27 §5)

The reference run is a state transformer on *meanings*: it never sees a `Value`. Its state is
the checker's `Env` with each position holding a meaning as a function of the future (`SVal`),
each binding its declared type as a `TyM`, the shape (which positions hold a borrow of which
label), and a label counter for fresh borrows. `MState.sstate` reads a checker state into one;
`SState.toMean` forgets the types.

[Access] on this state ends exactly the borrows the accessed position's meaning depends on
(`SState.access`), in label order; that the order does not matter is a lemma of the skeleton
(WF3). [End] is `Mean.semEnd` lifted (`SState.endLabel`).
-/

namespace Ochr.Meaning

/-- A meaning as a function of the future. -/
abbrev SVal : Type 3 := Future → Sem

/-- A semantic binding: its declared type, its meaning, and, for a function's binding of itself
(D78), the recursion it may make: the decreasing parameter and the rank its argument must stay
below (docs/24 §4, guarded recursion: a call that does not decrease means the error value). -/
structure SBinding : Type 3 where
  ty : TyS
  val : SVal
  /-- its declared-type reading (`Binding.decl`), an input of the aligned decisions -/
  decl : DeclInfo := .other
  recBound : Option (Nat × Nat) := none

structure SFrame : Type 3 where
  binds : List SBinding := []
  temps : List SVal := []

/-- A place a borrow is lent at (docs/31 D29, main's D90): a position, the path below it, and
whether the borrow has a FILL there (a returned borrow's: a sealed program over its hole, or the
mark `lent_k v`) or its one LOAN (a plain borrow's, `&p`). The reference's [Access] reads these and
nothing else; the relation makes them the checker's (`Env.sitesOf`). -/
structure Site where
  pos : Pos
  path : List Step
  fill : Bool

/-- A step's field: `.proj i` and `.field g` name the same field of a constructor value when they
agree on the constructor and the index (`Machine.stepV` follows both); `*` is none. -/
def _root_.Ochr.Step.key : Step → Option (Nat × Nat)
  | .deref => none
  | .proj i => some (0, i)
  | .field g => some (g.ctor, g.idx)

/-- A path compared by fields, its `*`s erased: a borrow means its content, so `*` is the identity
on meanings (`Sem.step .deref`), and two paths that differ only in where they put `*`s read the
same part of a meaning (docs/31 D67). -/
def pathKey (ψ : List Step) : List (Nat × Nat) := ψ.filterMap Step.key

/-- The CHECKER's key of a path: step by step, `*` included. The checker walks values, and its
walk tells `*` from a field (`stepV`), so statements about its own values (`Value.sitesOf`,
`Value.follow`, `Value.updAt`, the clauses about fills and moved parts) compare paths by this key;
the reference compares by `pathKey`. The two meet in the relation (docs/31 D67). -/
def walkKey (ψ : List Step) : List (Option (Nat × Nat)) := ψ.map Step.key

@[simp] theorem pathKey_nil : pathKey [] = [] := rfl
@[simp] theorem walkKey_nil : walkKey [] = [] := rfl

/-- [Access] of a place at `steps` reaches a site at the path `ψ` of the same position when the
site is on the path, at the place or inside its content (`accessPath`, then `accessInside`): one
path is a prefix of the other. -/
def dataHit (steps ψ : List Step) : Bool :=
  (pathKey ψ).isPrefixOf (pathKey steps) || (pathKey steps).isPrefixOf (pathKey ψ)

/-- [Access] for a match reaches the sites on the path and at the place, not inside its content
(`accessPath`, then `accessNeutralHead`: a sealed program at the place is a fill there). -/
def tagHit (steps ψ : List Step) : Bool := (pathKey ψ).isPrefixOf (pathKey steps)

structure SState : Type 3 where
  env : List SFrame
  shape : Pos → Option Nat
  nextLoan : Nat
  /-- where each borrow is lent (docs/31 D29); read only for the labels the state holds -/
  lent : Nat → List Site := fun _ => []
  /-- the type of each borrow's content, recorded when the borrow is made (docs/31 D66): the type
  of its holder's content, which a binding's stored type also gives and a parked temporary has no
  other record of; read only for the labels the state holds -/
  heldTy : Nat → TyM := fun _ => TyM.err
  /-- a whole member of each borrow's content type, recorded when the borrow is made (docs/31 D68):
  the content it was made from (`borrowPlace`), or a borrow-returning call's forward value. A place
  is read at the future that gives each live label its record (`typedFuture`); read only for the
  labels the state holds -/
  heldMem : Nat → Sem := fun _ => .err

namespace SState

def valAt (s : SState) : Pos → SVal
  | .bind f i => match s.env[f]?.bind (·.binds[i]?) with
    | some b => b.val
    | none => fun _ => .err
  | .temp f i => match s.env[f]?.bind (·.temps[i]?) with
    | some v => v
    | none => fun _ => .err

def tyAt (s : SState) : Pos → TyS
  | .bind f i => match s.env[f]?.bind (·.binds[i]?) with
    | some b => b.ty
    | none => .plain TyM.err
  | .temp _ _ => .plain TyM.err

def setAt (s : SState) (p : Pos) (v : SVal) : SState :=
  match p with
  | .bind f i => { s with env := s.env.modify f fun fr =>
      { fr with binds := fr.binds.modify i fun b => { b with val := v } } }
  | .temp f i => { s with env := s.env.modify f fun fr => { fr with temps := fr.temps.set i v } }

def positions (s : SState) : List Pos := Id.run do
  let mut out := #[]
  for h : f in [0:s.env.length] do
    let fr := s.env[f]
    for i in [0:fr.binds.length] do out := out.push (Pos.bind f i)
    for i in [0:fr.temps.length] do out := out.push (Pos.temp f i)
  pure out.toList

/-- Forget the types: the state as a `Mean`. -/
def toMean (s : SState) : Mean := ⟨s.positions, fun φ p => s.valAt p φ, s.shape⟩

/-- The meaning at `p` depends on label `l` (`Mean.dependsOn`). -/
def dependsOn (s : SState) (p : Pos) (l : Nat) : Prop := s.toMean.dependsOn p l

/-- Replace every position's meaning. -/
def mapVals (s : SState) (f : Pos → SVal → SVal) : SState :=
  { s with env := s.env.zipIdx.map fun (fr, fi) =>
      { binds := fr.binds.zipIdx.map fun (b, i) => { b with val := f (.bind fi i) b.val },
        temps := fr.temps.zipIdx.map fun (v, i) => f (.temp fi i) v } }

/-- A site's path at a borrow's holder, read in the borrow's content: its leading `*` dropped, if
any (a borrow means its content, docs/31 D67). -/
def _root_.Ochr.Meaning.inContent : List Step → List Step
  | .deref :: π => π
  | π => π

/-- [End l] on sites (docs/31 D29; main's `lendV (.ended l …)` with the substitution): each site of
any label at `l`'s holder `r`, at the path `σ`, lies in `l`'s content (the holder's meaning is that
content), and is replaced, for each site of `l`, by that site whole if it is a fill (a fill over
`l` becomes a fill over every borrow of `l`'s final content) and by the path `inContent σ` below
it, keeping its own kind, if it is `l`'s loan (the content replaces the loan, so a reborrow's loan
lands at its own path); `l` keeps no site. As first written only the sites at `*::π` were
re-rooted, a positional accident that `*`-erasure exposed (docs/31 D67,
`Regress/StarErasure.lean`); at the checker's states every site at a borrow holder is under its
`*`, so the two agree there. -/
def relend (s : SState) (l : Nat) (r : Pos) : Nat → List Site := fun m =>
  if m = l then [] else (s.lent m).flatMap fun x =>
    if x.pos = r then
      (s.lent l).map fun y => if y.fill then y else { y with path := y.path ++ inContent x.path, fill := x.fill }
    else [x]

/-- [End l] (docs/27 Def. 4): the holder `r` of `l` is forgotten and every meaning reads `l`'s
final content as what `r` holds now; the places `l` was lent pass to the borrows of that content
(`relend`). A label held nowhere is inert: nothing happens. -/
noncomputable def endLabel (s : SState) (l : Nat) : SState :=
  open Classical in
  match (s.positions.find? fun p => decide (s.shape p = some l)) with
  | some r =>
    let m := s.toMean.semEnd r l
    ({ s with shape := m.shape, lent := s.relend l r }).mapVals fun p _ => (m.val · p)
  | none => s

/-- The live labels, in label order. -/
def liveLabels (s : SState) : List Nat :=
  (s.positions.filterMap s.shape).mergeSort (· ≤ ·)

/-- **The future a place is read at** (docs/31 D68): each live label its recorded member, the given
future elsewhere. It agrees with the given future off the live labels and gives each live label a
whole member of its content type (at a related state), so the relation at typed futures applies to
it directly; which member is read matters only at a place that reads a live label it is not lent to,
which no related state has. -/
def typedFuture (s : SState) (φ : Future) : Future := fun l => if l ∈ s.liveLabels then s.heldMem l else φ l

/-- The label `l` has a site at `p` whose path `hit` accepts (`dataHit`, `tagHit`). -/
def reached (s : SState) (p : Pos) (hit : List Step → Bool) (l : Nat) : Bool :=
  (s.lent l).any fun x => decide (x.pos = p) && hit x.path

/-- [Access] of the position `p` (docs/31 D29, main's D90): end, in label order and to a fixpoint,
every live label with a site at `p` that `hit` accepts: `dataHit steps` for a read, a borrow, an
assignment and a drop of the place at `steps`, `tagHit steps` for a match. Ending one label passes
its sites to the borrows of its content (`relend`), which may then be reached in turn; there are
at most as many rounds as live labels. It reads sites only, never a meaning: the reference ends
a borrow as the checker does, from where it is lent, whatever the place's meaning depends on.

As first written (docs/27 §5) it ended the labels the observed meaning depends on (`obsDep`), and
the relation then had to carry the borrows the checker ended early (docs/31 D25, D27, D28). Main's
D90 made the checker's ends static; D29 made the reference's the same. -/
noncomputable def access (s : SState) (p : Pos) (hit : List Step → Bool) : SState :=
  let step (s : SState) : SState := (s.liveLabels.filter (s.reached p hit)).foldl endLabel s
  (List.range s.liveLabels.length).foldl (fun s _ => step s) s

/-- The label `l` is now lent at the sites `xs` (a fresh borrow's, or a borrow-returning call's). -/
def setLent (s : SState) (l : Nat) (xs : List Site) : SState :=
  { s with lent := fun m => if m = l then xs else s.lent m }

@[simp] theorem setLent_env (s : SState) (l : Nat) (xs : List Site) : (s.setLent l xs).env = s.env := rfl
@[simp] theorem setLent_shape (s : SState) (l : Nat) (xs : List Site) : (s.setLent l xs).shape = s.shape := rfl
@[simp] theorem setLent_nextLoan (s : SState) (l : Nat) (xs : List Site) :
    (s.setLent l xs).nextLoan = s.nextLoan := rfl
@[simp] theorem setLent_valAt (s : SState) (l : Nat) (xs : List Site) (p : Pos) :
    (s.setLent l xs).valAt p = s.valAt p := rfl
@[simp] theorem setLent_tyAt (s : SState) (l : Nat) (xs : List Site) (p : Pos) :
    (s.setLent l xs).tyAt p = s.tyAt p := rfl
@[simp] theorem setLent_positions (s : SState) (l : Nat) (xs : List Site) :
    (s.setLent l xs).positions = s.positions := rfl

/-- The borrow `l`'s content is of type `T` (docs/31 D66). -/
def setHeldTy (s : SState) (l : Nat) (T : TyM) : SState :=
  { s with heldTy := fun m => if m = l then T else s.heldTy m }

@[simp] theorem setHeldTy_env (s : SState) (l : Nat) (T : TyM) : (s.setHeldTy l T).env = s.env := rfl
@[simp] theorem setHeldTy_shape (s : SState) (l : Nat) (T : TyM) : (s.setHeldTy l T).shape = s.shape := rfl
@[simp] theorem setHeldTy_nextLoan (s : SState) (l : Nat) (T : TyM) : (s.setHeldTy l T).nextLoan = s.nextLoan := rfl
@[simp] theorem setHeldTy_lent (s : SState) (l : Nat) (T : TyM) : (s.setHeldTy l T).lent = s.lent := rfl
@[simp] theorem setHeldTy_valAt (s : SState) (l : Nat) (T : TyM) (p : Pos) :
    (s.setHeldTy l T).valAt p = s.valAt p := rfl
@[simp] theorem setHeldTy_tyAt (s : SState) (l : Nat) (T : TyM) (p : Pos) :
    (s.setHeldTy l T).tyAt p = s.tyAt p := rfl
@[simp] theorem setHeldTy_positions (s : SState) (l : Nat) (T : TyM) :
    (s.setHeldTy l T).positions = s.positions := rfl
@[simp] theorem setHeldTy_heldMem (s : SState) (l : Nat) (T : TyM) : (s.setHeldTy l T).heldMem = s.heldMem := rfl

/-- The borrow `l` is recorded with the whole member `v` of its content type (docs/31 D68). -/
def setHeldMem (s : SState) (l : Nat) (v : Sem) : SState :=
  { s with heldMem := fun m => if m = l then v else s.heldMem m }

@[simp] theorem setHeldMem_env (s : SState) (l : Nat) (v : Sem) : (s.setHeldMem l v).env = s.env := rfl
@[simp] theorem setHeldMem_shape (s : SState) (l : Nat) (v : Sem) : (s.setHeldMem l v).shape = s.shape := rfl
@[simp] theorem setHeldMem_nextLoan (s : SState) (l : Nat) (v : Sem) : (s.setHeldMem l v).nextLoan = s.nextLoan := rfl
@[simp] theorem setHeldMem_lent (s : SState) (l : Nat) (v : Sem) : (s.setHeldMem l v).lent = s.lent := rfl
@[simp] theorem setHeldMem_heldTy (s : SState) (l : Nat) (v : Sem) : (s.setHeldMem l v).heldTy = s.heldTy := rfl
@[simp] theorem setHeldMem_valAt (s : SState) (l : Nat) (v : Sem) (p : Pos) :
    (s.setHeldMem l v).valAt p = s.valAt p := rfl
@[simp] theorem setHeldMem_tyAt (s : SState) (l : Nat) (v : Sem) (p : Pos) :
    (s.setHeldMem l v).tyAt p = s.tyAt p := rfl
@[simp] theorem setHeldMem_positions (s : SState) (l : Nat) (v : Sem) :
    (s.setHeldMem l v).positions = s.positions := rfl

/-- The top frame's index. -/
def topIdx (s : SState) : Nat := s.env.length - 1

/-- De Bruijn variable `i` of the top frame, as a position. -/
def varPos (s : SState) (i : Nat) : Option Pos :=
  match s.env.getLast? with
  | some fr => if i < fr.binds.length then some (.bind s.topIdx (fr.binds.length - 1 - i)) else none
  | none => none

def pushFrame (s : SState) : SState := { s with env := s.env ++ [{}] }

/-- The frame a position is in. -/
def _root_.Ochr.Pos.frameOf : Pos → Nat
  | .bind f _ => f
  | .temp f _ => f

/-- A position one frame up: where `p` is in `s.under`. -/
def _root_.Ochr.Pos.up : Pos → Pos
  | .bind f i => .bind (f + 1) i
  | .temp f i => .temp (f + 1) i

/-- Where a position of `s.under` is in `s`: frame `f + 1` is `s`'s frame `f`; frame 0 is new. -/
def _root_.Ochr.Pos.down? : Pos → Option Pos
  | .bind (f + 1) i => some (.bind f i)
  | .temp (f + 1) i => some (.temp f i)
  | _ => none

/-- The state under a fresh bottom frame: frame `f` becomes frame `f + 1`, frame 0 is new and empty,
the holders and the sites move up with their frames. A closure's body runs in its creation state so
(`.fix`'s `bodyAt`, docs/31 D126), with `self` and the parameters pushed on the top frame: the
checker's `checkFix` frames, frame 0 for the borrow parameters' cells and the top frame holding the
captures, `self` and the parameters. For a global (formed in `[{}]`) the body's state is
`[{}, {self, params}]`; for a closure value (its code run in `stateOf 0 caps`), `[{}, {caps, self,
params}]`. A state with no frame (never a run's) is padded with one, so the closure's frame is always
above frame 0. -/
def under (s : SState) : SState :=
  { s with env := {} :: (if s.env.isEmpty then [{}] else s.env),
           shape := fun p => p.down?.bind s.shape,
           lent := fun l => (s.lent l).map fun x => { x with pos := x.pos.up } }

def pushBind (s : SState) (b : SBinding) : SState :=
  { s with env := s.env.modify s.topIdx fun fr => { fr with binds := fr.binds ++ [b] } }

/-- Push a binding on frame 0 (a closure's cell, docs/31 D126: the checker's `checkFix` binds a borrow
parameter's cell `x° ↦ loan l` in frame 0, below the body's frame). -/
def pushCell (s : SState) (b : SBinding) : SState :=
  { s with env := s.env.modify 0 fun fr => { fr with binds := fr.binds ++ [b] } }

def pushTemp (s : SState) (v : SVal) : SState :=
  { s with env := s.env.modify s.topIdx fun fr => { fr with temps := fr.temps ++ [v] } }

def freshLoan (s : SState) : Nat × SState := (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })

/-- The position holding the borrow of label `l`, if any. -/
noncomputable def holderOf (s : SState) (l : Nat) : Option Pos :=
  open Classical in s.positions.find? fun p => decide (s.shape p = some l)

/-- Take the holder of `l` away (the borrow moves elsewhere): the old holder is forgotten and no
longer in the shape. The caller records the new holder. -/
noncomputable def takeLabel (s : SState) (l : Nat) : SState :=
  match s.holderOf l with
  | some r => { (s.setAt r fun _ => .moved) with shape := fun p => if p = r then none else s.shape p }
  | none => s

/-- Park a borrow in a fresh temporary of the top frame, which becomes its holder (D14: a label
always has a holder, from its creation to its end). -/
noncomputable def pushTempShaped (s : SState) (v : SVal) (l : Nat) : SState :=
  let s' := s.pushTemp v
  match s'.env.getLast? with
  | some fr => { s' with shape := fun p => if p = .temp s'.topIdx (fr.temps.length - 1) then some l else s'.shape p }
  | none => s'

/-- The state's closed future: `φ` with every live label fixed to its holder's current content,
iterated as `access` iterates (a holder may itself read a live label). Until docs/31 D68 the run's
reads were at it; they are now at `typedFuture` (each live label its record), since the closed
future is not typed mid-run (`Regress/PartMoveRead.closed_not_typed`). Kept for that record and the
lemmas about it (`Locality`). -/
noncomputable def closedFuture (s : SState) (φ : Future) : Future :=
  (List.range s.liveLabels.length).foldl (fun ψ _ =>
    s.liveLabels.foldl (fun ψ l =>
      match s.holderOf l with
      | some r => ψ.upd l (s.valAt r ψ)
      | none => ψ) ψ) φ

/-- Drop the last binding of the top frame ([Let]'s drop; the borrow it holds is ended by the
drop, `run`'s `.letIn`). Its shape entry is cleared with it (mono-lemmas'
`DropHolderCounterexample`: a stale entry would make the next binding at that position a holder of a
borrow it never made). -/
def dropLast (s : SState) : SState :=
  let removed : Option Pos := match s.env.getLast? with
    | some fr => some (.bind s.topIdx (fr.binds.length - 1))
    | none => none
  { s with env := s.env.modify s.topIdx fun fr => { fr with binds := fr.binds.dropLast },
           shape := fun p => if some p = removed then none else s.shape p }

end SState

mutual
/-- The sites of the borrow `l` in a value held at `pos`, the value lying at `path` (docs/31 D29):
`l`'s loan where it is not inside a fill over `l`, each mark `lent_l` and each sealed program among
whose loans `l` is, read as a fill at its own place (a path goes through a mark, `Machine.stepV`,
and does not go into a sealed program). -/
def _root_.Ochr.Value.sitesOf (l : Nat) (pos : Pos) (path : List Step) : Value → List Site
  | .loan m => if m = l then [⟨pos, path, false⟩] else []
  | .gloan m w => if m = l then [⟨pos, path, true⟩] else Value.sitesOf l pos path w
  | .sealed t => if (Value.sealed t).hasLoan l then [⟨pos, path, true⟩] else []
  | .borrow _ w => Value.sitesOf l pos (path ++ [.deref]) w
  | .succ w => Value.sitesOf l pos (path ++ [.proj 0]) w
  | .ind ty c _ _ fs => Value.sitesOfFields l pos path ty c 0 fs
  | _ => []

def _root_.Ochr.Value.sitesOfFields (l : Nat) (pos : Pos) (path : List Step) (ty : String) (c : Nat) :
    Nat → List Value → List Site
  | _, [] => []
  | i, w :: ws => Value.sitesOf l pos (path ++ [.field ⟨ty, c, i, ""⟩]) w ++ Value.sitesOfFields l pos path ty c (i + 1) ws
end

/-- The sites of the borrow `l` in Ω: where the checker's [Access] finds it (docs/31 D29). -/
def _root_.Ochr.Env.sitesOf (env : Env) (l : Nat) : List Site :=
  (allPos env).flatMap fun p => (valAt env p).sitesOf l p []

section
variable (dm : DataModel) (C : CodeMeaning) (Γ : List IndDecl)

/-- A binding stored at a Π-type (`tPi`). -/
def _root_.Ochr.Binding.piTyped (b : Binding) : Bool :=
  match b.ty with
  | some (.tPi _ _ _) => true
  | _ => false

/-- **A binding's reference type** (docs/31 D123): its stored type's code (`Env.hintAt`), except at a
binding the checker marks as naming a function whose body is being checked (D78's `recUid`: the
function's binding of itself, and a closure's capture of it; stored at its Π-type), whose reference type is the context's
type of that function, `(C.global b.hint.name).2`. Such a binding holds the function `.gfn f` (its
name `f` the binding's: the checker rejects every other use of the name, `Steps/ParFacts.lean`), whose
meaning is already the context's (`Value.mean`'s `.gfn` clause), or, for a LEMMA since main's D162, the token `⋆`, whose
meaning `.proof` is the context's too (a closure at `Prop` means `.proof`, `closureAt`'s `0` clause, D12); for the definition being checked the
context has the stage closure at the weakened type (`MemBelow`), which is what the reference's body
frame binds (`fixBodyAt`), where the stored type is the full Π-type: no relation comparing stored
types position by position could hold at a function body's start. Keyed on the mark, as the
checker's own [Rec] is (D78: by syntax, never by comparing values), so no write changes it. -/
noncomputable def _root_.Ochr.Binding.refTy (ρ : Assignment) (env : Env) (f i : Nat) (b : Binding) : TyS :=
  if b.recUid.isSome && b.piTyped then (C.global b.hint.name).2 else Env.hintAt dm C Γ ρ env (.bind f i)

theorem _root_.Ochr.Binding.refTy_unmarked (ρ : Assignment) (env : Env) (f i : Nat) (b : Binding)
    (h : b.recUid = none) : Binding.refTy dm C Γ ρ env f i b = Env.hintAt dm C Γ ρ env (.bind f i) := by
  unfold Binding.refTy; rw [h]; rfl

theorem _root_.Ochr.Binding.refTy_of_ty (ρ : Assignment) (env : Env) (f i : Nat) (b : Binding)
    (h : b.piTyped = false) : Binding.refTy dm C Γ ρ env f i b = Env.hintAt dm C Γ ρ env (.bind f i) := by
  unfold Binding.refTy; rw [h, Bool.and_false]; rfl

theorem _root_.Ochr.Binding.refTy_marked (ρ : Assignment) (env : Env) (f i : Nat) (b : Binding) (u : Nat)
    (h : b.recUid = some u) (hp : b.piTyped = true) : Binding.refTy dm C Γ ρ env f i b = (C.global b.hint.name).2 := by
  unfold Binding.refTy; rw [h, hp]; rfl

/-- The checker's state read as a semantic state: each binding's value as a function of the
future at its reference type (`Binding.refTy`), each temporary's, the shape, and the label counter. A binding of a
function of itself carries no recursion mark here (the checker's `RecCtx` is a check's input);
the reference run sets it when it pushes a frame. -/
noncomputable def _root_.Ochr.MState.sstate (ρ : Assignment) (st : MState) : SState :=
  { env := st.env.toList.zipIdx.map fun (fr, f) =>
      { binds := fr.binds.toList.zipIdx.map fun (b, i) =>
          { ty := Binding.refTy dm C Γ ρ st.env f i b,
            val := fun φ => Env.mean dm C Γ ρ φ st.env (.bind f i),
            decl := b.decl },
        temps := fr.temps.toList.zipIdx.map fun (_, i) => fun φ => Env.mean dm C Γ ρ φ st.env (.temp f i) },
    shape := Env.shape st.env,
    nextLoan := st.nextLoan,
    lent := Env.sitesOf st.env }

end

end Ochr.Meaning
