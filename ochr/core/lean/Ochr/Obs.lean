import Ochr.Rules

/-!
# Places, owners and the footprint (RULES §3 paths, §4 Owners / Footprint)

The pure half of §4. The observation itself (`observe`) and `Id` (`idType`) run the
machine, so they live in `Machine.lean`.
-/

namespace Ochr

inductive Step where
  | deref
  | proj (i : Nat)
  | field (f : FieldRef)
deriving BEq, Inhabited

/-- A place as its root variable and the steps from it, root first. -/
def Place.steps : Place → Nat × List Step
  | .var i => (i, [])
  | .deref p => let (i, s) := p.steps; (i, s ++ [.deref])
  | .proj j p => let (i, s) := p.steps; (i, s ++ [.proj j])
  | .field g p => let (i, s) := p.steps; (i, s ++ [.field g])

/-- Two steps name the same part: `.i` of a value of a type with one constructor is that
constructor's field `i` (D81: the surface writes both, `p.i` and a pattern variable; a Nat's
`.0`, its predecessor, is never a constructor field). -/
def stepEq : Step → Step → Bool
  | .proj i, .field g | .field g, .proj i => g.ctor == 0 && g.idx == i
  | a, b => a == b

/-- Place `q` is a prefix of place `p` (both rooted in the same frame). -/
def placePrefix (q p : Place) : Bool :=
  let (i, qs) := q.steps
  let (j, ps) := p.steps
  i == j && qs.length ≤ ps.length && ((ps.take qs.length).zip qs).all fun (a, b) => stepEq a b

/-- The same place (up to `stepEq`). -/
def placeEq (q p : Place) : Bool :=
  q.steps.2.length == p.steps.2.length && placePrefix q p

/-- The block's renaming of its places to its parameters (`closeBlock`, K1; the function `Term.mapFreePlace` applies): at
depth `c`, a place under the `k`-th of the captures `q` becomes parameter `k` (`var (c + n - 1 - k)`, `n` the number of
captures), under `*` for a capture by `&` (mode 1), followed by the rest of the place's path; any other place is
unchanged. -/
def blockRen (caps : List (Place × Nat)) (c : Nat) (p : Place) : Place :=
  match caps.zipIdx.find? fun ((q, _), _) => placePrefix q p with
  | some ((q, mode), k) =>
    let param := Place.var (c + caps.length - 1 - k)
    let base := if mode == 1 then Place.deref param else param
    (p.steps.2.drop q.steps.2.length).foldl (fun acc st => match st with
      | .deref => .deref acc | .proj i => .proj i acc | .field g => .field g acc) base
  | none => p

/-- The block's match with the matches on its split captures reduced to their constructors' arms (K1(g),
`Term.selectArms`); the match itself when nothing is split. -/
def blockSel (split : List (Place × Option Nat)) (mt : Term) : Term :=
  if split.isEmpty then mt else mt.selectArms (fun p => (split.find? (placeEq ·.1 p)).map (·.2)) 0

/-- **The block's body** (`closeBlock`, D183, D187): the match (or `J`'s transported term), its split captures' arms
selected (`blockSel`), its places renamed to the parameters (`blockRen`). Pure, and here rather than in the machine, so
that whatever runs a block's body (the checker in every run, a reference semantics) runs this one text. -/
def blockBody (split : List (Place × Option Nat)) (caps : List (Place × Nat)) (mt : Term) : Term :=
  (blockSel split mt).mapFreePlace (blockRen caps) 0

/-- A step's code, for ordering places: `*` first, then `.i` by `i`, then a constructor's field by
constructor and index. -/
def Step.code : Step → List Nat
  | .deref => [0, 0, 0]
  | .proj i => [1, i, 0]
  | .field g => [2, g.ctor, g.idx]

/-- The order of a stuck block's captures: by the position of their root, the oldest binding (the
largest index) first, then by length, the shorter first, then by path (`Step.code`, read
lexicographically). Until 2026-11-28 the captures were sorted by root and length only, with
`Array.qsort`, so two captures of the same root and length (two fields of one place) came in the
order `qsort`'s pivoting left them in; the path decides it now (a note under D26). -/
def Place.capLt (a b : Place) : Bool :=
  b.root < a.root || (a.root == b.root &&
    natsLt (a.steps.2.length :: a.steps.2.flatMap Step.code) (b.steps.2.length :: b.steps.2.flatMap Step.code))

theorem Place.capLt_asymm (a b : Place) : a.capLt b = true → b.capLt a = false := by
  unfold Place.capLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  intro h
  rcases h with h | ⟨h1, h2⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (natsLt_asymm _ _ h2)⟩

theorem Place.capLt_ntrans (a b c : Place) : a.capLt b = false → b.capLt c = false → a.capLt c = false := by
  unfold Place.capLt
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  intro ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  refine ⟨by omega, ?_⟩
  by_cases hac : a.root = c.root
  · have hab : a.root = b.root := by omega
    have hbc : b.root = c.root := by omega
    rcases h1b with h | h
    · exact absurd hab h
    rcases h2b with h' | h'
    · exact absurd hbc h'
    exact Or.inr (natsLt_ntrans _ _ _ h h')
  · exact Or.inl hac

/-- A stuck block's captures in their order (`Place.capLt`), by the insertion sort `sortBy`: the
one place they are ordered (`Machine.closeBlock`). -/
def blockCapOrder (caps : Array (Place × Nat)) : Array (Place × Nat) :=
  (sortBy (fun a b => a.1.capLt b.1) caps.toList).toArray

/-- The ordered captures are the captures (a permutation). -/
theorem blockCapOrder_perm (caps : Array (Place × Nat)) :
    (blockCapOrder caps).toList.Perm caps.toList := by
  unfold blockCapOrder
  simpa using sortBy_perm _ caps.toList

/-- The ordered captures are sorted by `Place.capLt`: none comes before an earlier one. -/
theorem blockCapOrder_sorted (caps : Array (Place × Nat)) :
    (blockCapOrder caps).toList.Pairwise (fun a b => b.1.capLt a.1 = false) := by
  unfold blockCapOrder
  simpa using sortBy_sorted (fun a b : Place × Nat => a.1.capLt b.1)
    (fun a b => Place.capLt_asymm a.1 b.1) (fun a b c => Place.capLt_ntrans a.1 b.1 c.1) caps.toList

/-- One step of a path: `*` goes into the content of a borrow, `.i` into field `i` of a value
of a type with one constructor (D81: the checker admits `.i` only there, so the value's
constructor is its type's first and only one) or into the predecessor of `S v` (`.0` of a
`Nat`), `.g` into a field of a value built by the field's constructor. Every field of a proof
`⋆` is `⋆` (v2.0, D45: a match on a proof binds its fields as places holding `⋆`). -/
def stepV : Step → Value → Option Value
  -- static ends: a path goes through the mark of a place lent to a returned borrow ([Access]
  -- ends that borrow first wherever the mark is live, `firstLiveLoanOnPath`)
  | s, .gloan _ w => stepV s w
  | .deref, .borrow _ w => some w
  | .proj 0, .succ w => some w
  | .proj i, .ind _ 0 _ _ fs => fs[i]?
  | .field g, .ind t c _ _ fs => if t == g.ty && c == g.ctor then fs[g.idx]? else none
  | .proj _, .proof | .field _, .proof => some .proof
  | _, _ => none

def Value.follow (v : Value) : List Step → Option Value
  | [] => some v
  | s :: ss => (stepV s v).bind (·.follow ss)

/-- `k` applied under the `gloan` marks of a value (a step goes through a mark, `stepV`), the marks
kept. Structural on the value. -/
@[specialize] def Value.updUnderGloans (k : Value → Option Value) : Value → Option Value
  | .gloan l w => (Value.updUnderGloans k w).map (.gloan l)
  | v => k v
termination_by structural v => v

/-- Update the sub-value at a path. Structural on the path (each step consumes one; the marks a
step meets are kept by `updUnderGloans`, structural on the value), so the kernel can reduce it (it
was well-founded, which the kernel cannot compute through). -/
def Value.updAt (f : Value → Value) : List Step → Value → Option Value
  | [], v => some (f v)
  | s :: ss, v => Value.updUnderGloans (fun w => match s, w with
    | .deref, .borrow l w => (Value.updAt f ss w).map (.borrow l)
    | .proj 0, .succ w => (Value.updAt f ss w).map .succ
    | .proj i, .ind t 0 h ps fs => match fs[i]? with
      | some v => (Value.updAt f ss v).map fun v' => .ind t 0 h ps (fs.set i v')
      | none => none
    | .field g, .ind t c h ps fs =>
      match (if t == g.ty && c == g.ctor then fs[g.idx]? else none) with
      | some v => (Value.updAt f ss v).map fun v' => .ind t c h ps (fs.set g.idx v')
      | none => none
    | _, _ => none) v
termination_by structural ss => ss

/-- The value held at a position contains `borrow_ℓ` (borrows are never inside
sealed programs: only their loans are). -/
def Value.holdsBorrow (l : Nat) : Value → Bool
  | .borrow m w => m == l || w.holdsBorrow l
  | .succ w => w.holdsBorrow l
  | _ => false
termination_by structural v => v

/-- Take `borrow_ℓ v` out of a value: returns `v` and the value with `⊥` in its place. -/
def Value.takeBorrow (l : Nat) : Value → Option (Value × Value)
  | .borrow m w =>
      if m == l then some (w, .bot) else (w.takeBorrow l).map fun (c, w') => (c, .borrow m w')
  | .succ w => (w.takeBorrow l).map fun (c, w') => (c, .succ w')
  | _ => none
termination_by structural v => v

/-- D64 amended ([Open]): the value with the content of `borrow_ℓ` replaced by `c`. -/
def Value.setBorrowContent (v : Value) (l : Nat) (c : Value) : Value :=
  match v with
  | .borrow m w => if m == l then .borrow m c else .borrow m (w.setBorrowContent l c)
  | .succ w => .succ (w.setBorrowContent l c)
  | v => v
termination_by structural v

def findBorrow (env : Env) (l : Nat) : Option Pos :=
  (allPos env).find? fun p => (valAt env p).holdsBorrow l

/-- A loan is live when its borrow is in Ω. Inside a [Seal] run, a loan whose
borrow lives outside the run is inert (RULES §3 [Seal]). -/
def liveLoan (env : Env) (l : Nat) : Bool := (findBorrow env l).isSome

/-- A private copy that binds a call's arguments to evaluate a parameter or result type (an
argument's hint, [Call-type], the declared call type, a deferred parameter type) TAKES a borrow
argument from the position that holds it, leaving `⊥` there in the copy, so the copy's binding
is the borrow's one holder rather than a second one beside the caller's temporary or the callee's
parameter (each label has one holder: the meaning spine's (WF1)). D115: a call's arguments are
held in Ω, as temporaries, until the callee's frame binds them, so the borrow is always found
there (or in the parameter, once bound). Only a discarded copy differs. -/
def takeArgBorrow (w : Value) : M Unit := do
  let .borrow l _ := w | return
  let env := (← get).env
  let some p := findBorrow env l | return
  match (valAt env p).takeBorrow l with
  | some (_, rest) => setAt p rest
  | none => err s!"internal: borrow {l} is held at {repr p} but cannot be taken from it"

/-- D111: a borrow below the root of `v`. A borrow is a whole position's value (D48: never inside
data, a sealed program, a closure or a type), so this never holds of a value in Ω; the drops and
the overwrite assert it. -/
def Value.borrowBelowRoot : Value → Bool
  | .borrow _ w => w.hasBorrow
  | v => v.hasBorrow

mutual
/-- D111: the loans of `v` outside sealed programs (a sealed fill's text holds its borrow's hole,
D90): every one is live, its borrow in Ω (the meaning spine's (WF2)). A mark `lent_ℓ` is not a
loan here. -/
def Value.outerLoans : Value → List Nat
  | .loan l => [l]
  | .succ w | .tRef w | .borrow _ w | .gloan _ w => w.outerLoans
  | .tEq A a b => A.outerLoans ++ a.outerLoans ++ b.outerLoans
  | .clo cs _ _ | .tPi cs _ _ => Value.outerLoansList cs
  | .ind _ _ _ ps fs => Value.outerLoansList ps ++ Value.outerLoansList fs
  | .tInd _ fs => Value.outerLoansList fs
  | _ => []

def Value.outerLoansList : List Value → List Nat
  | [] => []
  | v :: vs => v.outerLoans ++ Value.outerLoansList vs
end

/-- The live labels of a list of loans, without duplicates, in order. -/
def liveIn (env : Env) (ls : List Nat) : List Nat :=
  ls.foldl (fun acc l => if !acc.contains l && liveLoan env l then acc ++ [l] else acc) []

def liveLoansIn (env : Env) (v : Value) : List Nat := liveIn env v.loans

/-- D67: the live loans in the part of `v` its place owns (`Value.ownedLoans`). -/
def liveOwnedLoansIn (env : Env) (v : Value) : List Nat :=
  v.ownedLoans.foldl (fun acc l => if !acc.contains l && liveLoan env l then acc ++ [l] else acc) []

def insertPos (p : Pos) : List Pos → List Pos
  | [] => [p]
  | q :: qs => if p == q then q :: qs else if p.lt q then p :: q :: qs else q :: insertPos p qs

def sortPos (ps : List Pos) : List Pos := ps.foldl (fun acc p => insertPos p acc) []

/-- The labels of the borrows held in Ω (the measure of `owners`). -/
def borrowLabels (env : Env) : List Nat :=
  (allPos env).filterMap fun p => match valAt env p with
    | .borrow m _ => some m
    | _ => none

theorem length_filter_notMem_cons_lt {L seen : List Nat} {l : Nat} (hl : l ∈ L) (hs : l ∉ seen) :
    (L.filter (fun x => x ∉ l :: seen)).length < (L.filter (fun x => x ∉ seen)).length := by
  have : L.filter (fun x => x ∉ l :: seen) = (L.filter (fun x => x ∉ seen)).filter (fun x => x ≠ l) := by
    rw [List.filter_filter]; congr 1; funext x; simp [List.mem_cons, not_or]
  rw [this, List.length_filter_lt_length_iff_exists]
  exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hs⟩, by simp⟩

theorem length_filter_notMem_cons_le {L seen : List Nat} {l : Nat} :
    (L.filter (fun x => x ∉ l :: seen)).length ≤ (L.filter (fun x => x ∉ seen)).length := by
  have : L.filter (fun x => x ∉ l :: seen) = (L.filter (fun x => x ∉ seen)).filter (fun x => x ≠ l) := by
    rw [List.filter_filter]; congr 1; funext x; simp [List.mem_cons, not_or]
  rw [this]; exact List.length_filter_le _ _

/-- `owners(ℓ)` (RULES §4): follow every occurrence of `loan_ℓ` outward. An occurrence
inside the content of `borrow_m` contributes `owners(m)`; one inside an owned value
contributes that binding. Terminates: each step follows a borrow of Ω not yet followed. -/
def owners (env : Env) (l : Nat) (seen : List Nat := []) : List Pos :=
  if hs : seen.contains l then [] else
  sortPos <| (allPos env).attach.flatMap fun ⟨p, hp⟩ =>
    if (valAt env p).hasLoan l then
      match hv : valAt env p with
      | .borrow m _ =>
        have : m ∈ borrowLabels env := List.mem_filterMap.mpr ⟨p, hp, by simp [hv]⟩
        owners env m (l :: seen)
      | _ => [p]
    else []
termination_by ((borrowLabels env).filter (fun x => x ∉ seen)).length + (if l ∈ borrowLabels env then 0 else 1)
decreasing_by
  have hs' : l ∉ seen := by simpa using hs
  by_cases hl : l ∈ borrowLabels env
  · have := length_filter_notMem_cons_lt (seen := seen) hl hs'
    simp only [hl, ‹m ∈ borrowLabels env›, if_true]; omega
  · have := length_filter_notMem_cons_le (L := borrowLabels env) (seen := seen) (l := l)
    simp only [hl, ‹m ∈ borrowLabels env›, if_true, if_false]; omega

/-- The footprint `W(t, u)` (RULES §4). Free places of the terms that are borrowed,
assigned, or rooted at a borrow-typed variable contribute their owners: `{x}` for a
place rooted at an owned `x`, `owners(ℓ)` for one rooted at a variable holding
`borrow_ℓ`, only when the variable is passed whole, not when it is only read through (D68).

The owners are listed in the order the terms first write or borrow them, then those only
reached through a borrow-typed variable, not in Ω's order: closing off a match re-orders Ω (a
sealed program binds its captures in its own order, and a borrow parameter's cell is not where
the caller's is) and turns a captured place's reads into reads through a borrow, and `Id`'s
conjunction must come out the same on every path (fuzz-port's R6). -/
-- Two paths, value-dependent by design (notes/two-paths-census.md, site 14): owners follow the environment's borrows and loans; the footprint at the generic call contains an instance's, and refinement turns the extra equations into ⊤ (Conjecture 2, item 6).
def footprint (env : Env) (ts : List Term) : List Pos := Id.run do
  let f := env.size - 1
  let n := env[f]!.binds.size
  let mut out : List Pos := []
  for writes in [true, false] do
    for t in ts do
      for (o, q, k) in t.freeOccs do
        if o < n then
          let pos := Pos.bind f (n - 1 - o)
          let b := env[f]!.binds[n - 1 - o]!
          let isRefTy := match b.ty with | some (.tRef _) => true | _ => false
          let ownersOfRoot : List Pos := match b.val with
            | .borrow m _ => owners env m
            -- D68: a place moved out is still observed (its equation is stuck): whether a stuck
            -- block's arm moved it differs between an abstract and a ground run
            | .bot => if !isRefTy then [pos] else []
            | _ => [pos]
          -- D68: only places written or borrowed are observed: a borrow variable passed whole (its
          -- callee may write through it) counts; one only read through (`*x`) does not
          let counts := if writes then k == .borrow || k == .assign
            else (isRefTy || b.val.isBorrow) && (k == .read && q matches .var _)
          if counts then
            for q in ownersOfRoot do
              unless out.contains q do out := out ++ [q]
  pure out

/-- D186 [Id]: the observing frame detached from everything below it (`Ω^O`), the state on which
`idType` computes the footprint and runs both sides. Two frames: a new frame 0 of cells, then the
top frame `O`, unchanged; every frame below `O` is dropped, and with it every site below `O` of a
label `O` holds. A borrow binding of `O` (declared `&T`, holding `borrow_ℓ`) gets a cell when ℓ is
*lent from below*: it has a site below `O`, or no site at all (a borrow a stuck call returned with
no borrow argument to lend it at). A site is a loan, a mark `lent_ℓ` or a hole of a sealed program
(`Value.hasLoan`). The cell, named after the binding, holds `loan_ℓ` at type `T`, as a function's
own check makes one cell per borrow parameter (`checkFix`): at ℓ's end it receives what was last
written through the borrow, ℓ's final. It is ℓ's one loan outside sealed programs: a borrow of a
place has one site, that place, so a label lent from below has no loan in `O`, only marks or
holes. A label every site of which is in `O` (a borrow of a local, a reborrow of a borrow `O`
holds) is internal: `owners` finds its owners in `O`, as before. A borrow a temporary of `O` holds
(an argument in flight) gets no cell: a side names no temporary, so no footprint reaches it, and
its sites below go with their frames. So an `Id` compares the same things in its function's own
check, at a call site and in a body run in place (the borrow arguments' finals, at their cells),
and no observation ends, tests or reads a borrow or a place below its own frame.
Defined on every state: a site in `O` of a label whose borrow is held below `O` (which F4 excludes
outside private copies, `endTopLoan`) is left as it is, and its loan is inert in `Ω^O`, as a loan
whose borrow lies outside a sealed program's re-run is ([End]).
Two paths, value-dependent by design (notes/two-paths-census.md, site 14): which labels are lent
from below is read off the environment's borrows and loans, as the footprint's owners are; every
path lends the same borrows from below (D90). -/
def detachEnv (env : Env) : Env := Id.run do
  let f := env.size - 1
  let fr := env[f]!
  let inO : Pos → Bool := fun | .bind g _ | .temp g _ => g == f
  let (top, below) := (allPos env).partition inO
  let mut cells : Array Binding := #[]
  for b in fr.binds do
    let (some (.tRef T), .borrow l _) := (b.ty, b.val) | continue
    if top.any (fun q => (valAt env q).hasLoan l) && !below.any (fun q => (valAt env q).hasLoan l) then
      continue
    cells := cells.push { hint := ⟨s!"{b.hint.name}°"⟩, ty := some T, val := .loan l }
  pure #[{ binds := cells }, fr]

end Ochr
