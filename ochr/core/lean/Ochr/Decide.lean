import Ochr.Located

/-!
# Decisions: declared types, and everything decided from them (paper §6.3)

The two evaluation paths (a definition's generic call, where calls and matches on abstract
values close off, and each instance, where they run) must take the same decisions, so no
decision that changes a result is read from a normal form. Every decision of that kind is
made here, from syntax, declarations and declared types: whether a term is erased and
whether it is a proof, a function type's class, which parameters are proofs, [Close]'s row,
whether a match is on a proof, the sort of a type, and (D80) whether a read copies and where a
value is `()` (η at `Unit`).

This module sits before `Ochr.Machine` in the import graph and does not import it: the
evaluator is not in scope here, so nothing in this file can run a term. What it reads is
syntax, the declarations, the state's tables (`Δ`, the signature, the declared reading
stored with each binding) and the *heads* of values passed to it: an inductive type's
declared sort, a Π-closure's codomain term (D54), a global's declared type, an abstract
value's `Δ` type, a sealed program's head call's declared codomain. Those are the same at
the generic call and at every instance, because evaluation preserves declared types (D55)
and refinement does not change a type's sort (`notes/two-paths-census.md`).

The value-dependent rules that legitimately live in the machine ([Split], `Eq`, conversion,
[Rec], footprints, the dependent-field checks) are listed with their stability arguments in
`notes/two-paths-census.md`.
-/

namespace Ochr

/-- What a call's result type is, for [Close]'s table and for P5. -/
inductive Kind where
  | prop | unit | ref | data
deriving BEq, Inhabited

/-- A syntactic guess at whether a type term denotes a proposition. -/
def isPropTerm? : Term → Option Bool
  | .id .. | .eq .. => some true
  | .nat | .unit | .ref _ | .sort _ => some false
  | .pi _ _ c => isPropTerm? c
  | _ => none
termination_by structural t => t

def syntacticKind? : Term → Option Kind
  | .unit => some .unit
  | .ref _ => some .ref
  | t => (isPropTerm? t).map fun b => if b then .prop else .data

/-- Is this term literally the sort `Prop`? -/
def isPropSort : Term → Bool
  | .sort 0 | .val (.sort 0) => true
  | _ => false

/-- Is a declared field type a proposition, read off the declaration: a parameter
declared `: Prop`, or a Prop inductive. -/
def fieldTermIsProp (d : IndDecl) (FT : Term) : M Bool := do
  match FT with
  | .place (.var j) => pure (j < d.params.length && isPropSort (d.params[d.params.length - 1 - j]!).2)
  | .tind m _ => pure ((← lookupInd m).sort == 0)
  -- D71: an equation field is a proof field
  | .eq _ _ _ => pure true
  -- K4: a call of a function declared to return `Prop` (a proof field, `h : Sorted(xs)`)
  | .call (.const f) _ _ => match (← get).globals.find? (·.name == f) with
    | some g => pure (g.ty matches .tPi _ (.pi _ _ (.sort 0)) _)
    | none => pure false
  | _ => pure false

/-- D110, D112 [Open]: a strong update (an assignment to a dependent TREE field,
`Machine.strongUpdate`) stores its value unchecked, and the field is then typed by what it holds.
That is meaningful only for a value whose content determines its type: a constructor value of a
data inductive, which records its declaration and parameters (D112: a tree, `DeclInfo.isTree`).
A proof, a borrow, a type or a function is not (D110: `Boom` stored `⋆` in a field whose type then
read as `Void`), and neither is a number or the unit value (D112: the set model reads a leaf at its
field's declared type, so a field never holds a leaf of another type). Any other value is an
ordinary checked write. Decided from the right-hand side's declared type (`declOf`), never from
its value or its computed type. -/
def strongStorable (d : DeclInfo) : Bool := d.isTree

/-- A field place is a proof iff its declared type is a proposition (syntactic, D42). -/
def fieldIsProof (g : FieldRef) : M Bool := do
  let d ← lookupInd g.ty
  match d.ctors[g.ctor]? with
  | some (_, fields) => match fields[g.idx]? with
    | some (_, FT) => fieldTermIsProp d FT
    | none => pure false
  | none => pure false

/-- D42 (v2.0): a constructor application of a Prop inductive is a proof, erased. -/
def ctorIsProof (ty : String) : M Bool := do
  pure ((← lookupInd ty).sort == 0)

/-- D45: large elimination (a match on a proof producing a non-proof) is allowed only
from a subsingleton: zero constructors, or one whose fields are all propositions. -/
def largeElim (d : IndDecl) : M Bool := do
  -- D107: a type being declared has no constructors yet in its entry: not known to be a subsingleton
  if d.declaring then return false
  match d.ctors with
  | [] => pure true
  | [(_, fields)] => fields.allM fun (_, FT) => fieldTermIsProp d FT
  | _ => pure false

/-- The error of a large elimination from a proof of a non-subsingleton (D45). -/
def subsingletonMsg (d : IndDecl) : String :=
  let why := if d.ctors.length ≥ 2 then s!"it has {d.ctors.length} constructors"
    else "its constructor has a field that is not a proposition"
  s!"[D45] a match on a proof of {d.name} returns a non-proof, but {d.name} is not a subsingleton ({why}): large elimination would tell apart proofs that proof irrelevance identifies"

/-- D45: the match `match p { … }` on constructors of `ty` (or with no arms) is by type. -/
def byTypeMatch (ty : String) (arms : List (Hint × Term)) : M Bool := do
  if arms.isEmpty then return true
  pure ((← lookupInd ty).sort == 0)

/-- Arms agree on what their declared type says (`any`, a zero-arm match, agrees with all).
Arms that are all proofs agree on a proof, whatever their shapes (a proof variable in one
arm, a function into proofs in another: applied, either is a proof). Arms of which some are
proofs and some not have no common declared type (`conflict`, D63): the paper's "a match has
each arm's" declared type is then undefined, and the match is rejected wherever its declared
type is read ([Type-pos], the erasure pre-pass). -/
def agreeDecl (ds : List DeclInfo) : DeclInfo :=
  if ds.contains .conflict then .conflict else
  match ds.filter (· != .any) with
  | [] => .any
  | d :: rest =>
    if rest.all (· == d) then d
    else if (d :: rest).all DeclInfo.isProof then .prop
    else if (d :: rest).any DeclInfo.isProof then .conflict
    -- D172: arms that are all borrows (or all functions returning one) agree on that, whatever
    -- their contents read (`&q` and `&r` at one type whose readings differ, `G1` and `G2`)
    else match (d :: rest).map DeclInfo.borrowShape with
      | some s :: ss => if ss.all (· == some s) then s else .other
      | _ => .other

/-- D77: the arms of a match that computes a type agree on what that type says. Equal readings
agree, and so do arms that are all proofs. Arms that differ while one of them is a Π-type do
not: a binding of such a type would take its erasure class, or whether its calls return a
borrow ([Close]'s row), from whichever arm a computation picks, which the two evaluation paths
need not agree on (`notes/stability.md`, site 7). That is a `conflict`, rejected where a binding
takes the type (`refineDecl`). Anything else is `other`. -/
def agreeTypeDecl (ds : List DeclInfo) : DeclInfo :=
  if ds.contains .conflict then .conflict else
  match ds.filter (· != .any) with
  | [] => .any
  | d :: rest =>
    if rest.all (· == d) then d
    else if (d :: rest).all DeclInfo.isProof then .prop
    else if (d :: rest).any (· matches .pi _) then .conflict
    else .other

/-- D143 (D128's rule at a codomain): the result type `c` of a function (a definition, a λ, a
Π-type term), whose declared reading is `cd` in the scope named `ns`, reads as a sort only where
it is written as one. The class of a function's calls is read from the written codomain
(`fnClass`: a written sort returns types), and the pre-pass reads each call by the codomain's
reading (`declOf`'s call case, through `.pi cd`); a codomain that reads as a sort without being
written as one (`let z = 0; Type`, `(); Type`, a match whose arms all return the sort) made the
pre-pass erase a call the run did not, an internal error at every use of the function. A codomain
that reads as data although its value is a sort (an ascription `(Type : Type₁)`, a constant or a
type function computing `Type`) is read as data on both paths, as D55 lets it, and is not held
here. A codomain that is an embedded value (a stuck block's function, whose class is given at its
call) is not written. `what` names the function (made only for the message). -/
def codomainWritten (what : Unit → String) (c : Term) (ns : List String) (cd : DeclInfo) : M Unit := do
  if c matches .sort _ | .val _ then return
  if let .sort l := cd then
    let S := (Term.sort l).pp []
    err s!"[D143] the result type of {what ()} is declared at {c.pp ns}, which reads as the sort {S} without being written as one: a function returning types has its result type written as a sort (write {S} there)"

/-- The error for a term with no declared type (D63). -/
def conflictMsg (t : Term) (ns : List String) : String :=
  s!"[D63] the arms of a match in {t.pp ns} disagree about being proofs (some are, some are not), so it has no declared type"

/-- The erasure pre-pass: whether a term is erased and whether it is a proof, decided
before it runs, from declared types. A proof is a term whose declared type is a
proposition; a call returning types is erased too (its context is not: D35). -/
def preFlags (t : Term) (d : DeclInfo) : M (Option (Bool × Bool)) := do
  if d == .conflict then err (conflictMsg t [])
  if d == .any then return none
  let p := d.isProof
  -- a stuck block's function (codomain the match's type, `.val B`) is a match: erased iff
  -- it is a proof, like any sequencing form (D35)
  let block := match t with
    | .call (.fix _ _ _ (.val _) _ _) _ _ | .call (.val (.clo _ (.fix _ _ _ (.val _) _ _) _)) _ _ => true
    | _ => false
  let e := p || (t matches .call ..) && !block && (d matches .sort _)
  pure (some (e, p))

/-- D96: the declared reading of the abstract value `σ`, frozen when it was made (`absDecl`). Every
decision about an unknown reads this, never its type, which a refinement can rewrite. -/
def absReading (σ : Nat) : M DeclInfo := do
  match (← get).absDecl[σ]? with
  | some d => pure d
  | none => err s!"INTERNAL [D96] σ{σ} has no frozen reading (please report)"

/-- D96: the declared readings of a closure's or Π-type's captures, as it recorded them when it was
formed (`rd`, D80, D82), as a scope (the last capture first). -/
def capReadings (cs : List Value) (rd : List (DeclInfo × Value)) : M (List DeclInfo) := do
  if rd.length < cs.length then
    err "INTERNAL [Capture] a captured value has no recorded declared reading (D82; please report)"
  pure ((rd.take cs.length).map (·.1)).reverse

/-- The sort of a sealed program that is a type (v1.4: "a sealed program of sort Prop is
a type"), read off its head call: in result form `L; C`, when the callee's codomain is a
sort. -/
def sealedSort? (t : Term) : M (Option Nat) := do
  let rec body : Term → Term
    | .letIn _ _ u => body u
    | u => u
  match body t with
  | .call (.val f) _ true =>
    let piTy ← match f with
      | .gfn n => pure (some (← lookupGlobal n).ty)
      | .clo cs (.fix _ hs ds c _ _) rd => pure (some (Value.tPi cs (.pi hs ds c) rd))
      -- D96: an unknown function by its frozen reading, `Π…. Type_l` reading as `.pi (.sort l)`
      | .abs σ => return (match ← absReading σ with | .pi (.sort l) => some l | _ => none)
      | _ => pure none
    match piTy with
    | some (.tPi _ (.pi _ _ (.sort l)) _) => pure (some l)
    | some (.tPi _ (.pi _ _ (.val (.sort l))) _) => pure (some l)
    | _ => pure none
  | _ => pure none

/-- D80 (R2), η at `Unit`: a value at a position whose declared type reads as `Unit` is `()`. A
value of `Unit` carries nothing, so this loses nothing; reading the declared type, never the
value's computed type, makes the two evaluation paths normalise at the same positions. -/
def etaUnit (d : DeclInfo) (v : Value) : Value := if d == .unit then .unit else v

/-- What a borrow type's reading says of the borrowed place (`other` for any other reading). -/
def DeclInfo.deref : DeclInfo → DeclInfo
  | .ref e => e
  | _ => .other

/-- D84: a type a match computes (a type function's arms, a match written where a type is
expected) is one of its arms' types, even where they all read as the same inductive: on the
generic call its value can be a stuck program and at an instance that inductive, so the reader
keeps it an alternative (`alt`), which every other decision reads as the inductive itself (copy,
fields, data) and the grain of a move does not see through (`jdGrain`). -/
def DeclInfo.throughMatch : DeclInfo → DeclInfo
  | d@(.ind ..) => .alt [d]
  | d => d

/-- D151: a function's and a function type's binder lists, its parameter names `hs` and its parameter
types `ds`, have one length. The two lists are read together only by `telescope` and by `sortOf` (a
Π-type's sort), each walking them in step and failing here when one ends before the other:
`telescope` reads every `fix` and `Π` of a declaration before anything runs (D55's pass), a function
or function type as it is formed and checked (`checkFix`, `piSort`), and every frame that binds a
function's parameters (`paramDecls`: a call's run and type, a comparison of Π-types). So no reader
pairs them short; before, they were zipped, `(fix _ (y) [Nat, Nat] : Nat := y)(1, 2)` was accepted,
and two Π-types whose second domains differ were convertible. -/
def bindersDiffer {α : Type} (hs : List Hint) (ds : List Term) : M α :=
  err s!"[D151] a function's binder lists differ in length: {hs.length} parameter names, {ds.length} parameter types"

/-- D160: the arguments `as` of a recursive call of a type function, met in its own body, pass each
of its type parameters (declared `: Prop` or `: Type_i`, `ds`) in its own position, as the
parameter itself; `top` is the first parameter's de Bruijn index at the call. -/
def ownTypeArgs : List Term → List Term → Nat → Bool
  | [], [], _ => true
  | d :: ds, a :: as, top =>
    (!(d matches .sort _) || match a with
      | .place (.var i) => i == top
      | _ => false) && ownTypeArgs ds as (top - 1)
  | _, _, _ => false

-- the declared-type readers are mutually recursive, on fuel (all checker code is total)
mutual

/-- What the declared type of a place says: a variable's, through a borrow the borrowed
type's, a constructor field's (a proof field is a proof). D80: a data field's is its declared
field type at the arguments its parent's declared type gives (`fieldDecl`). D81: `q.i` has `q`'s
class, so a field of a proof is a proof; of data it is field `i` of the one constructor of the
inductive `q`'s declared type reads as; a number's `.0` (its predecessor) is data the reader does
not see into. -/
def placeDecl (fuel : Nat) (sc : List DeclInfo) (p : Place) : M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match p with
  | .var i =>
    if h : i < sc.length then return sc[i]
    if (← get).liveScope then liveDecl (i - sc.length) else pure .other
  | .deref q =>
    match ← placeDecl fuel' sc q with
    | .ref d => pure d
    | _ => pure .other
  | .field g q =>
    if ← fieldIsProof g then return .prop
    fieldAt fuel' (← placeDecl fuel' sc q) g.ty g.ctor g.idx
  | .proj i q =>
    let r ← placeDecl fuel' sc q
    if r.isProof then return .prop
    let alts : List DeclInfo := match r with | .alt ds => ds | r => [r]
    let names : List String := alts.filterMap fun
      | .ind n _ => some n
      | _ => none
    match names.eraseDups with
    | [n] =>
      let d ← lookupInd n
      if d.ctors.length == 1 then fieldAt fuel' r n 0 i else pure .other
    | [] => pure .other
    | ns =>
      -- D172: alternatives naming several inductives (a type a match computes): the value is one
      -- of them, and `.i` is field `i` of its one constructor (the run takes it from the stored
      -- type; at a type with several constructors it is rejected), so it reads as those fields
      -- agree
      let fs ← ns.mapM fun n => do
        let d ← lookupInd n
        if d.ctors.length == 1 then some <$> fieldAt fuel' r n 0 i else pure none
      let fs := fs.filterMap id
      if fs.isEmpty then pure .other else pure (DeclInfo.joinAlt fs (agreeDecl fs))
termination_by structural fuel

/-- D80: what field `i` of constructor `c` of the inductive `n` says, in a value whose declared
type reads `r`: at `n`'s arguments when `r` is `n`, at each alternative that is `n` when `r`
is alternatives (in a match on `n`'s constructor, the value's type is one of those), `other`
when the reader cannot see `n` in `r`. -/
def fieldAt (fuel : Nat) (r : DeclInfo) (n : String) (c i : Nat) : M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let alts : List DeclInfo := match r with | .alt ds => ds | r => [r]
  let rs := alts.filterMap fun
    | .ind m args => if m == n then some args else none
    | _ => none
  if rs.isEmpty then return .other
  let d ← lookupInd n
  let fs ← rs.mapM fun args => fieldDecl fuel' d args c i
  pure (DeclInfo.joinAlt fs (agreeDecl fs))
termination_by structural fuel

/-- D80: what field `i` of constructor `c` of the inductive `d` says, at type arguments that
read `args`: its declared type term read as a type (`typeDecl`), in the scope of the parameters
and the earlier fields, each type parameter standing for its argument. A proof field is a
proof; any reading but data or a function type is `other`. The field types a declaration writes
are first-order data (D36), but a type parameter's argument may be a Π-type
(`Pair((Π(n : &Nat). &Nat), Nat)`): D172, its reading is kept, so a call of the field reads the
borrow it returns. -/
def fieldDecl (fuel : Nat) (d : IndDecl) (args : List DeclInfo) (c i : Nat) : M DeclInfo := withLive false do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let some (_, fields) := d.ctors[c]? | return .other
  let some (_, FT) := fields[i]? | return .other
  if ← fieldTermIsProp d FT then return .prop
  -- the scope of a field type: the parameters (`var 0` the last), then the fields (`var np …`)
  let (psc, pns, _) ← telescope fuel' false [] [] (d.params.map (·.1)) (d.params.map (·.2))
  let sc := psc ++ fields.reverse.map fun _ => DeclInfo.other
  let ns := pns ++ (fields.map (·.1)).reverse
  let tps := (List.range d.params.length).map fun j =>
    if d.paramIsType j then some (args.getD j .other) else none
  let r ← typeDecl fuel' false sc ns FT [] (tps.reverse ++ fields.map fun _ => none)
  -- D172: a function type is kept, so a borrow its calls return stays visible (a field at a type
  -- parameter instantiated at `Π(n : &Nat). &Nat`); it is a function into data or a borrow (a
  -- field's type parameter is declared `Type`, D140, never at a Π into a sort or a proposition)
  pure (if r.isData || r matches .pi _ then r else .other)
termination_by structural fuel

/-- D80, P3: a copy type, read off a declared type: `Unit`, a sort, a proposition or a Π-type
into proofs (D100), an inductive declared `copy`, a non-recursive inductive in `Type₀` with no
dependent constructor whose fields read as copy types at its arguments as written, and
alternatives (a type function's arms) each of which is one. Nothing else is one: a type
parameter (Ochr has no `copy` bounds), `Nat`, a Π-type into data or types, a borrow, a type the
reader cannot see through. Never read off a value or an evaluated type, so every evaluation path
decides it alike.

D100: copy-ness agrees with the sort decision. Every declared reading that is a proposition
(`DeclInfo.isProof`: `Prop`, or a Π-type whose codomain is one, by impredicativity) is a copy, as
its values are proofs, erased to `⋆`, which are freely reusable. Before, a Π into proofs read as
not a copy, so a place holding a proof function was moved by a read and could be dropped by the
join, while erasure and the model read its value as `⋆`. -/
def declCopy (fuel : Nat) (r : DeclInfo) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if r.isProof then return true
  match r with
  | .unit | .sort _ => pure true
  | .alt ds => ds.allM (declCopy fuel')
  | .ind n args =>
    let d ← lookupInd n
    if d.copy || d.sort == 0 then return true
    -- D107: a type being declared has no constructors yet in its entry: not known to be a copy
    if d.declaring then return false
    if d.ctors.any (fun (_, fs) => fs.any fun (_, FT) => FT.mentionsTInd n) then return false
    -- D64: a type with a dependent constructor is a copy type only when declared `copy`
    if (List.range d.ctors.length).any d.dependent then return false
    for ((_, fs), c) in d.ctors.zipIdx do
      for i in List.range fs.length do
        unless ← declCopy fuel' (← fieldDecl fuel' d args c i) do return false
    pure true
  | _ => pure false
termination_by structural fuel

/-- D80: what the declared codomain of a call of the global function `F` says, each type
parameter standing for its argument as written, read as a type in the caller's scope (`sc`,
`ns`): `Id(Word, w)` with `Id (A : Type₀) (x : A) : A` reads as `Word`. `other` when `F` is not
a global function. -/
def callDecl (fuel : Nat) (F : String) (as : List Term) (sc : List DeclInfo) (ns : List String) :
    M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let some g := (← get).globals.find? (·.name == F) | return .other
  let .tPi [] (.pi hs ds c) _ := g.ty | return .other
  let mut args : List (Option DeclInfo) := []
  for (d, a?) in ds.zip (as.map some ++ List.replicate (ds.length - as.length) none) do
    match d, a? with
    | .sort _, some a => args := args ++ [some (← typeDecl fuel' false sc ns a)]
    | _, _ => args := args ++ [none]
  withLive false do
    let (sc', ns', _) ← telescope fuel' false [] [] hs ds
    typeDecl fuel' false sc' ns' c [] args.reverse
termination_by structural fuel

/-- D80: what a closed type value says, data included: a global constant's declared type, or a
type constant's value. Each is formed once, from the empty environment, when its declaration
is checked, so no evaluation path changes it. -/
def closedTypeDecl (fuel : Nat) (T : Value) : M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .tUnit => pure .unit
  | .tInd n args =>
    let d ← lookupInd n
    if d.sort == 0 then return .prop
    pure (.ind n (← args.zipIdx.mapM fun (a, i) =>
      if d.paramIsType i then closedTypeDecl fuel' a else pure .other))
  | _ => valTypeDecl fuel' T
termination_by structural fuel

/-- D66: `&A` is well formed iff `A : Type₀`. With `Prop : Type₁`, everything in `Type₀` exists
at runtime: data types, function types into data or functions, a type parameter declared in
`Type₀`. Propositions (`P : Prop`), `Prop` and the universes are not in it. The sort is read off
the type (a stuck type's by its head's declared codomain); a type whose sort cannot be read is
not known to be in `Type₀` (fail-safe), and neither is a borrow type (no borrows of borrows). -/
def isBorrowable (fuel : Nat) (T : Value) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if T.typeHasRef then return false
  pure ((← sortOf? fuel' T) == some 1)

/-- The universe level of a type value (`0` is `Prop`), or `none` when the value is not known
to be a type: an abstract value whose type is not a sort, a sealed program whose head call's
codomain is not a sort, any other value. A total query. -/
def sortOf? (fuel : Nat) (T : Value) : M (Option Nat) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .abs σ => match ← absReading σ with     -- D96
    | .sort l => pure (some l)
    | _ => pure none
  | .sealed t => sealedSort? t
  | .tNat | .tUnit | .tRef _ | .tInd .. | .tEq .. | .sort _ | .tPi .. => some <$> sortOf fuel' T
  | _ => pure none

/-- The universe level of a type value: `0` is `Prop`. -/
def sortOf (fuel : Nat) (T : Value) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .tNat | .tUnit | .tRef _ => pure 1
  | .tInd n _ => pure (← lookupInd n).sort
  | .tEq .. => pure 0
  | .sort l => pure (sortSucc l)
  | .abs σ => match ← absReading σ with     -- D96
    | .sort l => pure l
    | _ => err s!"σ{σ} is not a type: its type, when it was made, does not read as a sort"
  | .sealed t => match ← sealedSort? t with
    | some l => pure l
    | none => err s!"{T} is not known to be a type"
  | .tPi cs (.pi hs ds c) rd => do
    -- D55: a type's declared sort is its computed sort, so a Π-type's sort is read off its
    -- parameter and codomain terms, each in the scope of the captured values and the earlier
    -- parameters, never by evaluating them (nothing in this module can run a term); D96: the
    -- captures by the readings recorded when the Π-type was formed
    let capSc ← capReadings cs rd
    let mut sc := capSc
    let mut ns : List String := cs.map fun _ => "κ"
    let mut l := 0
    -- D151: the names and the types in step, ending together
    let mut rest := ds
    for h in hs do
      let d :: more := rest | bindersDiffer hs ds
      rest := more
      l := max l (← declSort fuel' sc ns d)
      sc := (← typeDecl fuel' false sc ns d) :: sc
      ns := h.name :: ns
    unless rest.isEmpty do bindersDiffer hs ds
    let lb ← declSort fuel' sc ns c
    pure (if lb == 0 then 0 else max l lb)
  | _ => err s!"{T} is not a type"
termination_by structural fuel

/-- The sort of a type term, read off its declared type (D55): the level `l` when the term's
declared type is the sort `Type_l` (`0` is `Prop`). A term whose declared type is not known
(a hole) is taken to be data (level `1`), as `typePos` takes it. -/
def declSort (fuel : Nat) (sc : List DeclInfo) (ns : List String) (T : Term) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match ← declOf fuel' false sc ns T with
  | .sort l => pure l
  | .any => pure 1
  | _ => err s!"{T.pp ns} is not a type: its declared type is not a sort"
termination_by structural fuel

-- ### Declared types (D55) and the erasure pre-pass

/-- The declared type of a term, read from the declared types of its heads without
normalising (the D35 notion), in a scope saying what each variable's declared type says
(de Bruijn order; `ns` names them, for messages). With `chk`, every type position inside
the term is checked to have a sort as its declared type (D55); without, only the spine
that decides the result is read (the pre-pass at evaluation), the sorts of a Π-type's
components included (D86). The result is the same either way. -/
def declOf (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (t : Term) : M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let sub (u : Term) : M Unit := if chk then discard (declOf fuel' chk sc ns u) else pure ()
  match t with
  | .place p => placeDecl fuel' sc p
  | .borrow p => pure (.ref (← placeDecl fuel' sc p))
  | .zero => pure .other
  | .tt => pure .unit
  | .assign _ u => sub u; pure .unit     -- an assignment's value is `()`
  | .succ u => sub u; pure .other
  | .letIn h u w => do
    let d ← declOf fuel' chk sc ns u
    declOf fuel' chk (d :: sc) (h.name :: ns) w
  | .seq u w => sub u; declOf fuel' chk sc ns w
  | .matchNat _ z s =>
    let ds := [← declOf fuel' chk sc ns z, ← declOf fuel' chk sc ns s]
    let d := agreeDecl ds
    -- D63: checked where it is written, so that no accepted definition meets it at runtime
    -- (a dead arm is not typed, but the machine reads every term's declared type)
    if chk && d == .conflict then err (conflictMsg t ns)
    pure (DeclInfo.joinAlt ds d)
  | .matchInd _ _ arms =>
    let ds ← arms.mapM fun (_, a) => declOf fuel' chk sc ns a
    let d := agreeDecl ds
    if chk && d == .conflict then err (conflictMsg t ns)
    pure (DeclInfo.joinAlt ds d)
  | .const n =>     -- an unknown name is the machine's error, reported where it is met
    let some g := (← get).globals.find? (·.name == n) | return .any
    -- D80: a constant's declared type is closed, so its data is read too
    closedTypeDecl fuel' g.ty
  | .val v => valueDecl fuel' v
  | .sort l => pure (.sort (sortSucc l))
  | .nat | .unit => pure (.sort 1)
  | .ref A => discard (typePos fuel' chk sc ns A); pure (.sort 1)
  | .pi hs ds c => do
    let (sc', ns', l) ← telescope fuel' chk sc ns hs ds
    let lc ← typePos fuel' chk sc' ns' c
    -- D143: a codomain that reads as a sort is written as one
    if chk && !(c matches .sort _ | .val _) then
      codomainWritten (fun _ => s!"the function type {t.pp ns}") c ns' (← typeDecl fuel' false sc' ns' c)
    pure (.sort (if lc == 0 then 0 else max l lc))
  | .fix self hs ds c _ body => do
    let (sc', ns', _) ← telescope fuel' chk sc ns hs ds
    discard (typePos fuel' chk sc' ns' c)
    let cd ← typeDecl fuel' chk sc' ns' c
    if chk then
      -- D143: a codomain that reads as a sort is written as one (a constant, no parameters, is not
      -- a function: its declared type is read from its value, D80, the same on every path)
      unless ds.isEmpty do codomainWritten (fun _ => if self.name == "_" then "a λ" else self.name) c ns' cd
      -- the body sees the parameters, then `self`, then the enclosing scope
      let k := ds.length
      discard (declOf fuel' chk (sc'.take k ++ (DeclInfo.pi cd :: sc)) (ns'.take k ++ (self.name :: ns)) body)
    pure (.pi cd)
  | .call f as _ => do
    let df ← declOf fuel' chk sc ns f
    for a in as do sub a
    let r := match df with
      | .pi r => r
      | .prop => .prop      -- a proof applied is a proof (its type is a Π into a proposition)
      | .any => .any
      | _ => .other
    -- D80: a call of a global function with type parameters reads its codomain with each
    -- standing for its argument as written. Only data, or a borrow of it, is read so (the
    -- call's class and row are the callee's, D54), so no erasure decision changes
    if let .const F := f then
      if r == .other || r.isData || r matches .ref _ then
        let some g := (← get).globals.find? (·.name == F) | return r
        if let .tPi [] (.pi _ ds _) _ := g.ty then
          if ds.any (· matches .sort _) then
            let r' ← callDecl fuel' F as sc ns
            if (r'.isData && !(r matches .ref _)) || (r' matches .ref _ && r matches .ref _) then
              return r'
            -- D172: and a function into data or a borrow (`IdT((Π(n : &Nat). &Nat), Id1)`), so
            -- that its calls read the borrow; no erasure class reads it otherwise (`isDataFn`)
            if r == .other && r'.isDataFn then return r'
    pure r
  | .eq A a b | .id A a b => do
    discard (typePos fuel' chk sc ns A); sub a; sub b; pure (.sort 0)
  | .cong f h => sub f; sub h; pure .prop
  | .ascribe u A => do discard (typePos fuel' chk sc ns A); sub u; typeDecl fuel' chk sc ns A
  | .prim "J" [A, a, b, P, h, u] => do
    discard (typePos fuel' chk sc ns A)
    for x in [a, b, h, u] do sub x
    -- `J(…) : P(b)`, a proposition when `P` returns propositions
    match ← declOf fuel' chk sc ns P with
    | .pi (.sort 0) => pure .prop
    | _ => pure .other
  | .prim "hole" _ => pure .any     -- a hole's type is its context's (docs/07)
  | .prim "trans" as | .prim "symm" as | .prim "rewrite" as | .prim "rewriteR" as =>
    for a in as do sub a
    pure .prop   -- D60: `rewrite h in u` is `J`, a proof
  | .prim "split" [_, u] => declOf fuel' chk sc ns u   -- D61: its body's
  | .prim "clone" [u] => declOf fuel' chk sc ns u
  | .prim _ as => for a in as do sub a
                  pure .other
  | .tind n as => do
    -- D71: an argument at a value parameter is an erased position, not a type position
    let d ← lookupInd n
    for (a, i) in as.zipIdx do
      if d.paramIsType i then discard (typePos fuel' chk sc ns a) else sub a
    pure (.sort d.sort)
  | .ctor ty c _ ps as => do
    let d ← lookupInd ty
    for (p, i) in ps.zipIdx do
      if d.paramIsType i then discard (typePos fuel' chk sc ns p) else sub p
    for a in as do sub a
    if ← ctorIsProof ty then return .prop
    -- D80: its inductive at its parameters as written (unknown where they are inferred)
    let np := d.params.length
    let fs := ((d.ctors[c]?).map (·.2)).getD []
    let args ← if ps.length == np then
        ps.zipIdx.mapM fun (p, i) => if d.paramIsType i then typeDecl fuel' false sc ns p else pure .other
      else
        -- D172: a type parameter left to inference that a field is declared at, exactly (`x : A`,
        -- the parameter `var (np - 1 - j)` in a field's scope), is solved from that field's
        -- argument's type (`Machine.unifyParams`), so it reads as that argument does
        (List.range np).mapM fun j => do
          if !d.paramIsType j then return DeclInfo.other
          let atJ (FT : Term) : Bool := match FT with
            | .place (.var k) => k == np - 1 - j
            | _ => false
          match (fs.zip as).find? (atJ ·.1.2) with
          | some (_, a) => declOf fuel' false sc ns a
          | none => pure .other
    pure (.ind ty args)
termination_by structural fuel

/-- What a type term says as a declared type: a sort, a Π-type, a borrow type, or a
proposition when its own declared type is `Prop`.

D77: a call of a type function (a global whose declared codomain is a sort), `RefPred(0)`
with `RefPred (n : Nat) : Type₁ := Π(x : &Nat). Prop`, says what its body says as a type,
read from the body's syntax in the scope of the function's declared parameters: a Π-type
term, through `let`s and the arms of a match, which must agree (`agreeTypeDecl`). It used to
read `other`, and the binding's class was then recovered from the evaluated type or the
value (`refineDecl`), which a sealed argument at an instance does not have (stability:
`notes/stability.md`, site 7). The body is read, never run; `vis` lists the type functions being
unfolded, innermost first, each with its declared parameter types, and stops the unfolding of a
function inside its own body (`typeFnDecl`, D160).

`tsc` says, for each variable in scope (de Bruijn, aligned with `sc`), what it stands for as a
type, when that is known from syntax: a type function's type parameter stands for its call's
argument read as a type, and a `let` naming a type for that type. So `F(Π(x : &Nat). Prop)`
with `F (A : Type₁) : Type₁ := A` reads as the Π-type it is written with: the call's argument
is substituted into the body's reading, never evaluated. -/
def typeDecl (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (T : Term)
    (vis : List (String × List Term) := []) (tsc : List (Option DeclInfo) := []) :
    M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  -- the reading from the term's own declared type: a proposition if its declared sort is `Prop`
  let fallback : M DeclInfo := do
    match ← declOf fuel' false sc ns T with
    | .sort 0 => pure .prop
    | .any => pure .any
    | _ => pure .other
  match T with
  | .sort l => pure (.sort l)
  | .pi hs ds c => do
    let (sc', ns', _) ← telescope fuel' false sc ns hs ds
    pure (.pi (← typeDecl fuel' false sc' ns' c vis (List.replicate ds.length none ++ tsc)))
  | .ref A => pure (.ref (← typeDecl fuel' false sc ns A vis tsc))
  -- D80: data, read further for copy-or-move and η at `Unit`
  | .unit => pure .unit
  | .tind n as => do
    let d ← lookupInd n
    if d.sort == 0 then return .prop
    pure (.ind n (← as.zipIdx.mapM fun (a, i) =>
      if d.paramIsType i then typeDecl fuel' false sc ns a vis tsc else pure .other))
  | .val v => valTypeDecl fuel' v
  | .place (.var i) => match tsc[i]? with
    | some (some d) => pure d
    | _ => fallback
  | .letIn h u w => do
    -- a `let` naming a type (`let A = Π(…). P; A`) makes its variable stand for that type
    let d ← declOf fuel' false sc ns u
    let td ← if d matches .sort _ then some <$> typeDecl fuel' false sc ns u vis tsc else pure none
    typeDecl fuel' false (d :: sc) (h.name :: ns) w vis (td :: tsc)
  | .seq _ w => typeDecl fuel' false sc ns w vis tsc
  | .matchNat _ z s =>
    let ds := [← typeDecl fuel' false sc ns z vis tsc, ← typeDecl fuel' false sc ns s vis tsc]
    pure (DeclInfo.joinAlt ds (agreeTypeDecl ds)).throughMatch
  | .matchInd _ _ arms =>
    let ds ← arms.mapM fun (_, a) => typeDecl fuel' false sc ns a vis tsc
    pure (DeclInfo.joinAlt ds (agreeTypeDecl ds)).throughMatch
  | .call (.const F) as _ => typeFnDecl fuel' F vis sc ns tsc as fallback
  -- D160: a call through the own-name slot of the type function being unfolded, the innermost
  -- (`vis`'s head). Its scope is closed (its parameters, then the slot) and every binder read
  -- inside it is pushed in front, so the slot is the last binding of `sc`
  | .call (.place (.var i)) as _ => match vis with
    | (F, _) :: _ =>
      if i + 1 == sc.length then typeFnDecl fuel' F vis sc ns tsc as fallback else fallback
    | [] => fallback
  | .const F => do
    -- a constant that is a type (`T0 : Type₁ := Π(x : &Nat). Prop`): its closed value's head,
    -- the same on every path; only a Π-type or data (D80) is read through it, as for type
    -- functions
    match (← get).globals.find? (·.name == F) with
    | some g => match g.fn?, g.val with
      | none, v@(.tPi ..) => valTypeDecl fuel' v
      | none, v@(.tUnit) | none, v@(.tInd ..) => do
        let r ← closedTypeDecl fuel' v
        if r.isData then pure r else fallback
      | _, _ => fallback
    | none => fallback
  | _ => fallback
termination_by structural fuel

/-- D77: what a call of the global `F` says as a type, when `F` is a type function: its body's
reading as a type (`typeDecl`), in the scope of its declared parameters (and itself), each type
parameter standing for the call's argument at it read as a type in the caller's scope
(`sc`, `ns`, `tsc`). `dflt` when `F` is not a type function.

D160, a call of `F` met while `F` is being unfolded (`vis` holds it: a recursive call, through
`F`'s own-name slot or by name) is not unfolded again. Where it passes each type parameter of `F`
in its own position (`ownTypeArgs`: in `F`'s own body, the unfolding being the innermost), its
value is, by induction on the unfolding, a value of the reading being computed, so it reads
`.any`, which agrees with every arm: the reading is the agreement of the other arms, the fixpoint,
exact (value parameters may change: they enter no reading). Any other recursive call reads as
`dflt`, what its declared type says (`F`'s codomain is a sort: `other`, data the reader does not
see through, or a proposition at `Prop`): at other type arguments its value is a value of `F`'s
reading at those, which may be another type, and reading it there would mean unfolding again, at
arguments that can grow without end (`F(Box(X), j)`). Before, every recursive call read `.any`:
with `G (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => G(Tr2, j), }`, `G(Unit, 1)`
read `Unit` and is `Tr2`, and η at `Unit` turned every `x : G(Unit, 1)` into `()`. -/
def typeFnDecl (fuel : Nat) (F : String) (vis : List (String × List Term)) (sc : List DeclInfo)
    (ns : List String) (tsc : List (Option DeclInfo)) (as : List Term) (dflt : M DeclInfo) :
    M DeclInfo := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  -- D160: a recursive call
  if vis.any (·.1 == F) then
    return ← match vis with
      | (G, ds) :: _ => if G == F && ownTypeArgs ds as (sc.length - 2) then pure .any else dflt
      | [] => dflt
  let some g := (← get).globals.find? (·.name == F) | return ← dflt
  let some (.fix _ hs ds c _ body) := g.fn? | return ← dflt
  let .sort l := c | return ← dflt
  let (sc', ns', _) ← telescope fuel' false [] [] hs ds
  let k := ds.length
  -- a type parameter (declared `: Prop` or `: Type_i`) stands for its argument read as a type
  let mut args : List (Option DeclInfo) := []
  for (d, a?) in ds.zip (as.map some ++ List.replicate (k - as.length) none) do
    match d, a? with
    | .sort _, some a => args := args ++ [some (← typeDecl fuel' false sc ns a vis tsc)]
    | _, _ => args := args ++ [none]
  -- the function's own-name slot (`by`) holds it at its declared type, as a value function's
  -- does (`declOf`'s `fix`); `typeDecl` reads a call through it as a recursive call (D160)
  let d ← typeDecl fuel' false (sc'.take k ++ [DeclInfo.pi (.sort l)]) (ns'.take k ++ [F]) body
    ((F, ds) :: vis) (args.reverse ++ [none])
  -- only a Π-type is read through the body: a body that computes to a sort or a proposition
  -- keeps the call's declared reading (D35, D55: `U(n)` computing to `Prop` is not a sort, so a
  -- function into `U(n)` returns data, `ErasureBySyntax.W`; `Fording.Sneak`), and a conflict
  -- between the arms' erasure classes is the call's reading, rejected where it is used. D80:
  -- so is data (`UU(n)` reads as `Unit` when every arm of `UU` does), which no erasure
  -- decision reads
  match d with
  | .pi _ | .conflict => pure d
  | _ => if d.isData then pure d else dflt
termination_by structural fuel

/-- A term written where a type is expected: its sort, read off its declared type (`1` when not
known). With `chk`, its declared type must be a sort (D55).

D86: the sort is read in both modes, so `declOf`'s answer does not depend on `chk`. It used to
be `1` without `chk`, and every decision reads `declOf` without it, so every Π-type term read
as `Type₀`: `Π(x : Nat). Prop`, in `Type₁`, and `Π(y : Nat). Eq(Nat, y, y)`, a proposition.
`sortOf` then put `Π(f : Π(x : Nat). Prop). Nat` in `Type₀` (typing rejected it with its
INTERNAL [D55] assertion), a `let` of a proposition so written did not bind a proposition
(INTERNAL [pre-pass]), and the type of a function, which no assertion checks, let D66 borrow a
function in `Type₁` or a proof. -/
def typePos (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (T : Term) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match ← declOf fuel' chk sc ns T with
  | .sort l => pure l
  | .any => pure 1
  | .conflict => if chk then err (conflictMsg T ns) else pure 1
  | _ =>
    if !chk then return 1
    err s!"[D55] {T.pp ns} is written where a type is expected, but its declared type is not a sort (it is a type only by computation)"
termination_by structural fuel

/-- A telescope of binder types, each in the scope of the earlier ones: the extended
scope, and the largest of their sorts. -/
def telescope (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (hs : List Hint)
    (ds : List Term) : M (List DeclInfo × List String × Nat) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let mut sc := sc
  let mut ns := ns
  let mut l := 0
  -- D151: the names and the types in step, ending together
  let mut rest := ds
  for h in hs do
    let d :: more := rest | bindersDiffer hs ds
    rest := more
    l := max l (← typePos fuel' chk sc ns d)
    sc := (← typeDecl fuel' chk sc ns d) :: sc
    ns := h.name :: ns
  unless rest.isEmpty do bindersDiffer hs ds
  pure (sc, ns, l)
termination_by structural fuel

/-- D112 [Open]: field `i` of constructor `c` of `d` is a LEAF field: dependent (its declared type
mentions an earlier field), not a proof field, and its declared type, read in its own scope, the
parameters and the fields as `fieldDecl` reads it (D168; `typeDecl`, through type-function
bodies), is not a TREE at
every instance (`DeclInfo.isTree`): it may hold a number, the unit value, a function or a value of
a type parameter. A leaf does not say which instance of the field's type it was written at, so
it is never typed by its content: like a proof field, it is invalidated by a write or borrow
through an index field its type mentions, and an assignment to it is checked at its type at the
current contents ([Open]). Decided from the declaration alone. -/
def fieldIsLeaf (fuel : Nat) (d : IndDecl) (c i : Nat) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if !d.fieldDependent c i then return false
  let some (_, fields) := d.ctors[c]? | return false
  let some (_, FT) := fields[i]? | return false
  if ← fieldTermIsProp d FT then return false
  -- D168: the scope of a field type, as the resolver lays it out and `fieldDecl` reads it: the
  -- parameters (`var 0` the last), then all the fields (field `j` at `var (np + k - 1 - j)`)
  let (psc, pns, _) ← telescope fuel' false [] [] (d.params.map (·.1)) (d.params.map (·.2))
  let sc := psc ++ fields.reverse.map fun _ => DeclInfo.other
  let ns := pns ++ (fields.map (·.1)).reverse
  pure !(← typeDecl fuel' false sc ns FT).isTree

/-- What a runtime value's declared type says (an embedded value, a capture). -/
def valueDecl (fuel : Nat) (v : Value) : M DeclInfo := withLive false do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match v with
  | .proof => pure .prop
  | .sort l => pure (.sort (sortSucc l))
  | .tNat | .tUnit | .tRef _ | .tInd .. | .tEq .. | .tPi .. =>
    pure (.sort (← sortOf fuel' v))
  | .gfn n => valTypeDecl fuel' (← lookupGlobal n).ty
  | .clo cs (.fix _ hs ds c _ _) rd => do
    let capSc ← capReadings cs rd     -- D96: as recorded when the closure was formed
    let (sc', ns', _) ← telescope fuel' false capSc [] hs ds
    pure (.pi (← typeDecl fuel' false sc' ns' c))
  | .abs σ => absReading σ     -- D96: frozen when σ was made
  | .sealed t => declOf fuel' false [] [] t
  | .borrow _ _ => pure (.ref .other)
  | _ => pure .other
termination_by structural fuel

/-- What a type value says as a declared type (a stored or global type). -/
def valTypeDecl (fuel : Nat) (T : Value) : M DeclInfo := withLive false do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .sort l => pure (.sort l)
  | .tPi cs (.pi hs ds c) rd => do
    let capSc ← capReadings cs rd     -- D96
    let (sc', ns', _) ← telescope fuel' false capSc [] hs ds
    pure (.pi (← typeDecl fuel' false sc' ns' c))
  | .tRef A => pure (.ref (← valTypeDecl fuel' A))
  | _ => pure (if ← isPropV fuel' T then .prop else .other)
termination_by structural fuel

/-- What each parameter's declared type says, each in the scope of the captured values
and the earlier parameters, and what the codomain says. -/
def paramDecls (fuel : Nat) (cs : List Value) (rd : List (DeclInfo × Value)) (hs : List Hint) (ds : List Term) (c : Term) :
    M (List DeclInfo × DeclInfo) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let capSc ← capReadings cs rd     -- D96
  let (sc', ns', _) ← telescope fuel' false capSc [] hs ds
  pure ((sc'.take ds.length).reverse, ← typeDecl fuel' false sc' ns' c)

/-- A binding's declared reading, which every decision about the binding reads (its erasure,
whether a call through it is a statement). It is its declared type's reading as a type
(`typeDecl`): read from syntax and declared types alone, the same on both evaluation paths.

D77 (`notes/stability.md`, site 7): this used to be completed from values, for a declared
type that is a Π-type only after computing (`p : Pow(Nat)`): from the evaluated type, or from
the value bound (a closure's own Π-type, an abstract value's type). A sealed function value
at an instance has neither, so the instance read `other` (data) where the generic call read
the evaluated Π-type's class, and the pre-pass and the run then disagreed (`InstPow` in
`Examples/Functions.lean`). `typeDecl` now reads a type function's Π-type off its body, which
makes the completion unnecessary. A type whose arms are Π-types erased differently has no
class, and a binding of it is rejected. -/
def refineDecl (d : DeclInfo) : M DeclInfo := do
  if d == .conflict then
    err "[D77] this binding's type is computed by a type function whose arms are Π-types whose calls are erased differently (some return types or proofs, some data): its erasure class would be decided by computation"
  pure d

/-- Whether a statement argument runs in place rather than on a private copy (`stmtArgIf`):
exactly when its declared type is a borrow type. D77 (`notes/stability.md`, site 6): this used
to be read off the argument's value (does it hold a borrow or a loan), which equals the type
test only on well-formed states (A.5 condition 5, and no borrows in data), an invariant of the
machine that is not proved. Read from the declared type, the two paths agree by construction. -/
def stmtArgInPlace (fuel : Nat) (a : Term) : M Bool := do
  pure ((← withLive true (declOf fuel false [] [] a)) matches .ref _)

/-- Push captured values as bindings, each with its binding's declared type and what that type
says, as the closure or Π-type recorded them when it was formed (`rd`; D80, D82). D161: and with
the proof flag every binding carries, read off that recorded reading (its declared type has
declared sort `Prop`), so that a capture is a binding like any other: a stuck block that takes a
captured proof declares its parameter a proof by it, as for any binding, never by its type's value. -/
def pushCaps (fuel : Nat) (cs : List Value) (rd : List (DeclInfo × Value) := []) : M Unit := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  for (v, i) in cs.zipIdx do
    let some (d, T) := rd[i]?
      | err s!"INTERNAL [Capture] the captured value {v} has no recorded declared type (D82; please report)"
    modifyFrame (← topIdx) fun fr =>
      { fr with binds := fr.binds.push { hint := ⟨"κ"⟩, ty := some T, val := v, proof := d.isProof, decl := d, cap := true } }

/-- Is a type a proposition? (P5, and proof irrelevance: a value of a proposition is `⋆`.) -/
def isPropV (fuel : Nat) (T : Value) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .tEq .. => pure true
  | .tInd n _ => pure ((← lookupInd n).sort == 0)
  | .tNat | .tUnit | .tRef _ | .sort _ => pure false
  | .tPi .. => pure ((← fnClass fuel' T) == 2)
  | .abs σ => pure ((← absReading σ) == .sort 0)     -- D96
  | .sealed t => pure ((← sealedSort? t) == some 0)
  | _ => pure false
termination_by structural fuel

/-- The erasure class of a function type (D28, D35): 1 = it returns types, 2 = it
returns proofs, 0 = it returns data. v1.7: read off the codomain *term*, for top-level
and local functions alike: types if it is syntactically a sort, proofs if its declared
sort is `Prop` (`typeDecl`, D63), never by evaluating it (formal-appendix BoomL). The
function of a stuck block (codomain `.val B`, the match's type) returns proofs if `B`
has sort `Prop` and data otherwise, so the block is erased exactly when its match is
(BoomB). It reads the state and never writes it. -/
def fnClass (fuel : Nat) (piTy : Value) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match piTy with
    | .tPi cs (.pi hs ds c) rd =>
      match c with
      | .sort _ => pure 1
      | .val _ => pure 0     -- a stuck block's function (`closeBlock`): its class is given at its call
      | _ =>
        -- read from the codomain term, never evaluated (D35), by the one reader of declared
        -- types (`typeDecl`, D63): proofs if the codomain's declared sort is `Prop`
        let capSc ← capReadings cs rd     -- D96
        let (sc', ns', _) ← telescope fuel' false capSc [] hs ds
        pure (if (← typeDecl fuel' false sc' ns' c).isProof then 2 else 0)
    | _ => pure 0
termination_by structural fuel

/-- v1.7 (D35): which parameters are proofs, i.e. declared of sort Prop, read by the one
reader of declared types (`typeDecl` over the telescope, in the scope of the captured values and
the earlier parameters, D63). The same flags wherever parameters are bound: the body, [Def]
and [Call-type]. -/
def paramFlags (fuel : Nat) (cs : List Value) (rd : List (DeclInfo × Value)) (ds : List Term) : M (List Bool) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let quick : Term → Bool := fun
    | .nat | .unit | .ref _ | .sort _ => true
    | _ => false
  if ds.all quick then return ds.map fun _ => false
  let capSc ← capReadings cs rd     -- D96
  let (sc', _, _) ← telescope fuel' false capSc [] (ds.map fun _ => ⟨"_"⟩) ds
  pure ((sc'.take ds.length).reverse.map (·.isProof))

/-- Is this leaf (a place, constant or `λ`) a proof, i.e. declared of sort Prop? A
variable by its binding's declared reading, as the pre-pass reads it (`preFlags`); a constructor
field by its declared type (v2.0: a parameter declared `: Prop`, or a Prop inductive); other
sub-places and captured values never are.

D100: by the declared reading, not the binding's `proof` flag. They differed at one kind of
binding: a recursive proof function's binding of itself in its body (`runBodyCore`, `checkFix`),
which held the function itself rather than `⋆` so that [Rec] saw the recursive calls made through
it (D78), with its flag `false`. Read by the flag, such a binding captured by a stuck block was a
proof by the pre-pass and not one after running (INTERNAL [pre-pass], `Recursion.C1`). Since D162
that binding holds `⋆`, flagged a proof (the function it stands for is read off its mark,
`recHead`), so the flag and the reading agree at every binding. -/
def leafProof (fuel : Nat) (t : Term) (v : Value) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match t with
  | .place (.var i) => match ← varPos i with
    | .bind f j => pure (← get).env[f]!.binds[j]!.decl.isProof
    | _ => pure false
  | .place (.field g _) => fieldIsProof g      -- v2.0: a field declared of a proposition
  | .place (.proj _ q) => leafProof fuel' (.place q) v   -- D81: its parent's class
  | .const n => pure (← valTypeDecl fuel' (← lookupGlobal n).ty).isProof
  | .fix .. => match v with
    | .proof => pure true
    | .clo cs (.fix _ hs ds c _ _) rd => pure ((← fnClass fuel' (.tPi cs (.pi hs ds c) rd)) == 2)
    | _ => pure false
  | _ => pure false

/-- The class of a declared type: a sort (its inhabitants are types), a proposition
(its inhabitants are proofs), or data. Read off the type's constructor or, for a
sealed type, off its head call's declared codomain; never by normalising further. -/
def typeClass (fuel : Nat) (T : Value) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match T with
  | .sort _ => pure 1
  | .tEq .. => pure 2
  | .tInd n _ => pure (if (← lookupInd n).sort == 0 then 2 else 0)
  | .tPi .. => pure (if (← fnClass fuel' T) == 2 then 2 else 0)
  | .sealed t => pure (if (← sealedSort? t) == some 0 then 2 else 0)
  | .abs σ => match ← absReading σ with     -- D96
    | .sort 0 => pure 2
    | _ => pure 0
  | _ => pure 0

/-- `J(A, a, b, P, h, t)` is a proof when the motive returns propositions. -/
def jErased (fuel : Nat) (P : Term) : M Bool := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  pure ((← withLive true (declOf fuel' false [] [] P)) matches .pi (.sort 0))

def kindOf (fuel : Nat) (B : Value) : M Kind := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if ← isPropV fuel' B then return .prop
  match B with
  | .tUnit => pure .unit
  | .tRef _ => pure .ref
  | _ => pure .data

/-- [Close]'s row read from the declared codomain `B` (v1.7, D35): syntactically `Unit`,
`&T`, or anything else. A stuck block's codomain is the match's type. -/
def declKind (fuel : Nat) (piTy : Value) : M Kind := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match piTy with
  | .tPi _ (.pi _ _ c) _ => match c with
    | .unit => pure .unit
    | .ref _ => pure .ref
    | .val B => do let k ← kindOf fuel' B; pure (if k == .prop then .data else k)
    | _ => pure .data
  | _ => err s!"not a function type: {piTy}"

end

/-! ## D165: which places a write invalidates -/

/-- The field steps of a place, each with the place it is a field of (innermost first): what a
write or borrow through the place passes through ([Open], `openWrite`). -/
def Place.fieldPrefixes : Place → List (Place × FieldRef)
  | .field g q => (q, g) :: Place.fieldPrefixes q
  | .deref q | .proj _ q => Place.fieldPrefixes q
  | .var _ => []

/-- The name of a place's last field step (the invalidated field's, for the trace line). -/
def Place.lastFieldName : Place → String
  | .field f _ => f.name
  | _ => ""

/-- **The places a write or a borrow of `p` invalidates** (D64 [Open], D112; D165): for each field step `(q, g)` of
`p` (`Place.fieldPrefixes`, innermost first) whose field `g` is an index field of its constructor, every sibling
`q.j` (in field order) whose declared type mentions `g` and that is a proof field or a LEAF field (`fieldIsLeaf`). Each
with whether it is a leaf (else a proof field, which holds `⋆`) and the index field written through (for the trace
line). From the declarations alone.

D165: a decision, as `jdMoves` is: it reads the tables (`inds`, and through `fieldTermIsProp` and
`fieldIsLeaf` the inductive declarations and the globals) and never the run. `Machine.openWrite`
acts on its answer, in its order, reading off the state only whether each place exists. -/
def invalidated (fuel : Nat) (p : Place) : M (List (Place × Bool × FieldRef)) := do
  let inds := (← get).inds
  let per ← p.fieldPrefixes.mapM fun (q, g) => do
    let some d := inds.find? (·.name == g.ty) | pure []
    if !(d.indexFields g.ctor).contains g.idx then pure [] else
    let cands ← ((d.ctors[g.ctor]!).2.zipIdx).mapM fun ((fname, FT), j) => do
      if j != g.idx && (d.fieldRefs g.ctor FT).contains g.idx then
        let proof ← fieldTermIsProp d FT
        let leaf ← if proof then pure false else fieldIsLeaf fuel d g.ctor j
        pure (if proof || leaf then some (Place.field ⟨g.ty, g.ctor, j, fname⟩ q, leaf, g) else none)
      else pure none
    pure (cands.filterMap id)
  pure per.flatten

/-! ## D105: where a constructor's unwritten parameter is inferred from a field's type -/

/-- D105: parameter `i` of the inductive `d` is a position at which an unwritten parameter of a
constructor is inferred from a field's type: its declared type is `Prop` or `Type₀` (the argument
there is a proposition or a type of data), or a type in `Prop` or `Type₀` (a proof, a number, a
data value). A parameter declared `Type₁` or above, a value of a type in `Type₁` or above, or a
function into a universe is not: the semantic model reads a parameter back from a value's type
only at the former (`Meaning/DataModel/ParamSolve.lean` on `spine-datamodel`). Read from the
declaration's parameter telescope (each type in the scope of the earlier parameters, `typePos`),
never from a run. -/
def inferablePos (fuel : Nat) (d : IndDecl) (i : Nat) : M Bool := withLive false do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match d.params[i]? with
  | none => pure false
  | some (_, .sort l) => pure (l ≤ 1)
  | some (_, PT) =>
    let earlier := d.params.take i
    let (sc, ns, _) ← telescope fuel' false [] [] (earlier.map (·.1)) (earlier.map (·.2))
    pure ((← typePos fuel' false sc ns PT) ≤ 1)
termination_by structural fuel

/-- D105: what of a field's declared type `FT` an unwritten parameter of its constructor is
inferred from (`Machine.unifyParams` matches it against the type of the field's value): `FT`
itself, so a field whose type is a parameter (`x : A`) solves it at any level, and the
arguments of an inductive type former at its inferable positions (`inferablePos`), at any
depth. An argument at any other position is cut (`unit`, which determines nothing), so a
parameter that stands in the fields' types only there is not inferred: it must be written, or
come from the type the context expects. -/
def inferFrom (fuel : Nat) (FT : Term) : M Term := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  match FT with
  | .tind m as =>
    let d ← lookupInd m
    let mut out := #[]
    for (a, i) in as.zipIdx do
      out := out.push (← if ← inferablePos fuel' d i then inferFrom fuel' a else pure Term.unit)
    pure (.tind m out.toList)
  | _ => pure FT
termination_by structural fuel

/-- D96: a fresh abstract value of type `T`, its declared reading frozen with it: what `T` says as a
declared type (`valTypeDecl`), read now, from `T` and the frozen readings of the unknowns it names.
Returns its name. -/
def freshAbsR (fuel : Nat) (T : Value) : M Nat := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  freshAbs T (← valTypeDecl fuel' T)

/-- A fresh abstract value of type `T`. D80: never `()` by `T`, which is a computed type; a fresh
value made for a position whose declared type reads as `Unit` is `()` there (`etaUnit`). -/
def absOf (fuel : Nat) (T : Value) : M Value := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  pure (.abs (← freshAbsR fuel' T))

/-- D80: a fresh abstract value of type `T` for a position whose declared type reads `d`: `()`
where `d` reads as `Unit` (`etaUnit`). -/
def absAt (fuel : Nat) (d : DeclInfo) (T : Value) : M Value := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if d == .unit then pure .unit else absOf fuel' T

/-- A value standing for an arbitrary inhabitant of `A`, used only to compute sorts. -/
def genericValue (fuel : Nat) (A : Value) (d : DeclInfo := .other) : M Value := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if ← isPropV fuel' A then return .proof
  -- D80: `()` where the position's declared type `d` reads as `Unit`
  match A with
  | .tRef T => pure (.borrow (← freshLoan) (← absAt fuel' d.deref T))
  | _ => absAt fuel' d A


/-! ## D84: the join of a match, read from syntax and declared types

Which outer places a match leaves moved, read from the match's syntax and declared types and
never from a run (§6.3), so that the generic call, where a match on an unknown closes off as a
stuck block that takes them by move (K1), and every instance, where one arm runs and the others'
moves are dropped at its end (`Machine.joinDrop`), leave the same places moved, each at the same
grain. -/

/-- `stepEq` (Machine): `.i` of a type with one constructor is that constructor's field `i`. -/
def jdStepEq : Step → Step → Bool
  | .proj i, .field g | .field g, .proj i => g.ctor == 0 && g.idx == i
  | a, b => a == b

/-- `q` is a prefix of `p` (`Machine.placePrefix`). -/
def jdPrefix (q p : Place) : Bool :=
  let (i, qs) := q.steps
  let (j, ps) := p.steps
  i == j && qs.length ≤ ps.length && ((ps.take qs.length).zip qs).all fun (a, b) => jdStepEq a b

/-- A move of `m` moves `p` too: `p` is `m` or a part of it, not reached through a borrow (moving
a borrow variable moves the borrow, not its lender's content). -/
def jdCovers (m p : Place) : Bool :=
  jdPrefix m p && !((p.steps.2.drop m.steps.2.length).contains .deref)

/-- Add a moved place: one already covered adds nothing; one that covers others replaces them. -/
def jdAdd (acc : List Place) (p : Place) : List Place :=
  if acc.any (jdCovers · p) then acc else (acc.filter fun m => !jdCovers p m) ++ [p]

/-- The places under `p` are whole again ([Assign] refills them). -/
def jdRefill (acc : List Place) (p : Place) : List Place :=
  acc.filter fun m => !jdPrefix p m

/-- A place after `steps`, appended in order. -/
def jdExtend (q : Place) : List Step → Place
  | [] => q
  | .deref :: ss => jdExtend (.deref q) ss
  | .proj i :: ss => jdExtend (.proj i q) ss
  | .field g :: ss => jdExtend (.field g q) ss

/-- The grain of a move, decided from declared types: a field step (`p.g`, `p.i`) is kept only
through a value whose declared type reads as an inductive with one constructor, read without a
type-level match (`DeclInfo.throughMatch`). Such a value is that inductive on every path, so the
generic call names its fields (`Machine.movedPlace` η-refines an unknown or a sealed program to
the constructor). Through anything else (a type with several constructors, a type a match
computes, a type parameter, a number's predecessor) the generic call cannot name the field, and
the move is of the value whole on every path. `m` is in the frame's indices.

D101: a `*` step is through a place declared a borrow (`&T`), or the arm is rejected. An arm the
run does not take is never run, so this is the only check its moves get, and a dereference of
something that is not a borrow (a proof, a field of a data value) is ill-typed there as anywhere:
Rust type-checks every arm. Before, such a move reached the drop at the join, which re-rooted it
to a `⋆` or read through a borrow's mark and did nothing. -/
def jdGrain (fuel : Nat) (m : Place) : M Place := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let (r, ss) := m.steps
  let mut cur : Place := .var r
  for st in ss do
    let ok ← match st with
      | .deref =>
        if (← placeDecl fuel' [] cur) matches .ref _ then pure true
        else err s!"[Join] an arm of the match moves a place through * of a place not declared a borrow"
      | .proj _ | .field _ =>
        match ← placeDecl fuel' [] cur with
        | .ind n _ => pure ((← lookupInd n).ctors.length == 1)
        | _ => pure false
    unless ok do return cur
    cur := jdExtend cur [st]
  pure cur

/-- A place written at `c` binders, in the frame's indices: an outer place, or a place through a
local borrow `r` (`let r = &q`, `al`) that is the borrowed place's (`throughLocalBorrow`'s rule,
by syntax); `none` for a place local to the term. -/
def jdResolve (al : List (Option Place)) (p : Place) : Option Place :=
  let c := al.length
  let (r, ss) := p.steps
  if r ≥ c then some (jdExtend (.var (r - c)) ss)
  else match al[r]?, ss with
    | some (some q), .deref :: rest => some (jdExtend q rest)
    | _, _ => none

/-- K1(a): every variable a function or Π-type in `t` mentions is moved (a closure captures whole
variables by move, unless their declared type is a copy type), whether or not a run forms it. -/
def jdFns (fuel : Nat) (sc : List DeclInfo) (t : Term) (acc : List Place) : M (List Place) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let c := sc.length
  let mut acc := acc
  for (o, _) in t.fnOccs 0 do
    if o < c then continue
    unless ← declCopy fuel' (← placeDecl fuel' sc (.var o)) do acc := jdAdd acc (.var (o - c))
  pure acc

mutual
/-- The outer places moved after a run of `t` from a state whose moved places are `acc`, as the
machine moves them: [Read] of a place whose declared type is not a copy type, a borrow variable
read whole, a closure's capture (`jdFns`); an assignment refills what it covers. Skipped: what
runs on its own copy (an erased term, by the pre-pass, D68), and what reads in place (a call's
head, `clone`, `peek`, a block's read-only capture). `sc` and `al`: the binders crossed so far,
their readings and, for a borrow of a place (`let r = &q`), that place. A match is the join of
its arms (`jdMatch`). Places are in the frame's indices. -/
def jdMoves (fuel : Nat) (sc : List DeclInfo) (al : List (Option Place)) (t : Term) (acc : List Place) :
    M (List Place) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  if !(t matches .val _) then
    if let some (true, _) ← preFlags t (← declOf fuel' false sc [] t) then return acc
  match t with
  | .place p =>
    let some q := jdResolve al p | return acc
    let d ← placeDecl fuel' sc p
    if (p matches .var _) && (d matches .ref _) then return jdAdd acc q
    if ← declCopy fuel' d then return acc
    pure (jdAdd acc q)
  | .assign p u =>
    let acc ← jdMoves fuel' sc al u acc
    pure (match jdResolve al p with
      | some q => jdRefill acc q
      | none => acc)
  | .letIn _ u w =>
    let acc ← jdMoves fuel' sc al u acc
    let a := match u with
      | .borrow q => jdResolve al q
      | _ => none
    jdMoves fuel' ((← declOf fuel' false sc [] u) :: sc) (a :: al) w acc
  | .seq u w => jdMoves fuel' sc al w (← jdMoves fuel' sc al u acc)
  | .succ u | .ascribe u _ => jdMoves fuel' sc al u acc
  | .call f as _ =>
    let acc ← match f with
      | .place _ | .const _ | .val _ => pure acc
      | _ => jdMoves fuel' sc al f acc
    jdMovesList fuel' sc al as acc
  -- a constructor's parameters are types, evaluated on a copy: they move nothing (D84 amendment)
  | .ctor _ _ _ _ as => jdMovesList fuel' sc al as acc
  | .prim "J" [_, _, _, _, _, u] => jdMoves fuel' sc al u acc
  | .prim "clone" _ | .prim "peek" _ | .prim "inplace" _ => pure acc
  | .prim _ as => jdMovesList fuel' sc al as acc
  | .fix .. | .pi .. => jdFns fuel' sc t acc
  | .matchNat _ z s => jdMatch fuel' sc al t [z, s] acc
  | .matchInd _ _ arms => jdMatch fuel' sc al t (arms.map (·.2)) acc
  | _ => pure acc
termination_by structural fuel

def jdMovesList (fuel : Nat) (sc : List DeclInfo) (al : List (Option Place)) :
    List Term → List Place → M (List Place)
  | [], acc => pure acc
  | t :: ts, acc => do
    let fuel' + 1 := fuel | exhausted "out of fuel"
    jdMovesList fuel' sc al ts (← jdMoves fuel' sc al t acc)
termination_by structural fuel

/-- D84 [Join]: the moved places after a match are the lattice join of its arms' end states
(moved ⊔ whole = moved): a place is moved after it if some arm, run from `acc`, leaves it moved
net of that arm's refills. So is every variable a function in any arm captures (K1(a)) and
every borrow variable an arm reads or assigns whole (K1(b)), as the block takes them. Each is
taken at its grain (`jdGrain`): a move under the fields of an unknown constructor is a move of
the scrutinee whole, Rust's "maybe partly moved"; a place already moved at entry is carried as
it is (D129); and a place the match uses whole, part of which
is moved, is moved whole (K1(g)). So the join is exactly what the block takes by move. -/
def jdMatch (fuel : Nat) (sc : List DeclInfo) (al : List (Option Place)) (t : Term) (arms : List Term)
    (acc : List Place) : M (List Place) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let c := sc.length
  let mut u : List Place := []
  for a in arms do
    for m in ← jdMoves fuel' sc al a acc do u := jdAdd u m
  u ← jdFns fuel' sc t u
  for (c', q, k) in t.blockOccs false 0 do
    if let .var i := q then
      if i ≥ c' + c && (k == .read || k == .assign) then
        let o := i - c'
        if (← placeDecl fuel' sc (.var o)) matches .ref _ then u := jdAdd u (.var (o - c))
  -- D129: only the places the arms add are taken at their grain; the places already moved at
  -- entry (`acc`) are carried as they are. They were moved exactly, on every path, before the
  -- match; re-grained, a moved `x.n` of a type with several constructors came back as the whole
  -- `x`, and the join dropped `x.m` with it
  let mut grained : List Place := []
  for m in u do grained := jdAdd grained (← if acc.contains m then pure m else jdGrain fuel' m)
  -- K1(g): a place the match uses whole (not as a scrutinee), part of which some arm moves, is
  -- taken whole by the block, so it is moved whole: the shortest such prefix of each moved place
  let mut wholes : List Place := []
  for (c', q, k) in t.blockOccs false 0 do
    if k != .scrut && q.root ≥ c' + c then wholes := wholes ++ [q.mapRoot fun r => .var (r - c' - c)]
  let mut out : List Place := []
  for m in grained do
    let under := wholes.filter fun w => jdCovers w m && w.steps.2.length < m.steps.2.length
    match under.foldl (fun (b : Option Place) w => match b with
        | some b' => if w.steps.2.length < b'.steps.2.length then some w else some b'
        | none => some w) none with
    | some w => out := jdAdd out w
    | none => out := jdAdd out m
  pure out
termination_by structural fuel
end

/-! ## D84: the type-state of a side of `Id` ([Id-typestate])

`Id(A, t, u)` is well formed only where `t` and `u` leave the same type-state: the same outer
places moved, the same borrow bindings consumed, re-pointed and left open. Then swapping `u` for
`t` in a typed context can never cause a move or borrow error. Read from syntax and declared
types, as the join is (`jdMoves`), never from a run. -/

/-- What a side of `Id` leaves of the bindings outside it, in the frame's indices. -/
structure TypeState where
  /-- owned places it leaves moved, at the join's grain -/
  moved : List Place := []
  /-- borrow bindings it consumes: moved whole (passed to a call, into a `let`, returned) -/
  consumed : List Place := []
  /-- borrow bindings it assigns whole (re-points), and does not then consume -/
  repointed : List Place := []
  /-- places it leaves moved through a borrow binding (`*y`), not refilled -/
  leftOpen : List Place := []

mutual
/-- The outer borrow bindings a run of `t` assigns whole (`y := …`), outside what runs on its
own copy (an erased term) and what a function forms (closures capture no borrows). -/
def jdAssigns (fuel : Nat) (sc : List DeclInfo) (t : Term) (acc : List Place) : M (List Place) := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let c := sc.length
  if !(t matches .val _) then
    if let some (true, _) ← preFlags t (← declOf fuel' false sc [] t) then return acc
  match t with
  | .assign p u =>
    let acc ← jdAssigns fuel' sc u acc
    if let .var i := p then
      if i ≥ c then
        if (← placeDecl fuel' sc p) matches .ref _ then return jdAdd acc (.var (i - c))
    pure acc
  | .letIn _ u w =>
    let acc ← jdAssigns fuel' sc u acc
    jdAssigns fuel' ((← declOf fuel' false sc [] u) :: sc) w acc
  | .seq u w => jdAssigns fuel' sc w (← jdAssigns fuel' sc u acc)
  | .succ u | .ascribe u _ => jdAssigns fuel' sc u acc
  | .call f as _ => jdAssignsList fuel' sc as (← jdAssigns fuel' sc f acc)
  | .ctor _ _ _ _ as => jdAssignsList fuel' sc as acc
  | .prim "J" [_, _, _, _, _, u] => jdAssigns fuel' sc u acc
  | .prim _ as => jdAssignsList fuel' sc as acc
  | .matchNat _ z s => jdAssigns fuel' sc s (← jdAssigns fuel' sc z acc)
  | .matchInd _ _ arms => jdAssignsList fuel' sc (arms.map (·.2)) acc
  | _ => pure acc
termination_by structural fuel

def jdAssignsList (fuel : Nat) (sc : List DeclInfo) : List Term → List Place → M (List Place)
  | [], acc => pure acc
  | t :: ts, acc => do
    let fuel' + 1 := fuel | exhausted "out of fuel"
    jdAssignsList fuel' sc ts (← jdAssigns fuel' sc t acc)
termination_by structural fuel
end

/-- D84 [Id-typestate]: the type-state a side `t` leaves, at the frame where the `Id` is formed:
its moves (`jdMoves`, net of its refills, joins and closures included) sorted into owned places,
borrow bindings consumed and places left open through a borrow, and the borrow bindings it
re-points and does not consume. -/
def typeState (fuel : Nat) (t : Term) : M TypeState := do
  let fuel' + 1 := fuel | exhausted "out of fuel"
  let ms ← jdMoves fuel' [] [] t []
  let mut ts : TypeState := {}
  for m in ms do
    if m.steps.2.contains .deref then ts := { ts with leftOpen := ts.leftOpen ++ [m] }
    else if (m matches .var _) && ((← placeDecl fuel' [] m) matches .ref _) then
      ts := { ts with consumed := ts.consumed ++ [m] }
    else ts := { ts with moved := ts.moved ++ [m] }
  for y in ← jdAssigns fuel' [] t [] do
    unless ts.consumed.any (jdCovers · y) do ts := { ts with repointed := ts.repointed ++ [y] }
  pure ts

/-- The first place of `a` that `b` does not have (equal places: each a prefix of the other). -/
def jdMissing (a b : List Place) : Option Place :=
  a.find? fun p => !b.any fun q => jdPrefix p q && jdPrefix q p

end Ochr
