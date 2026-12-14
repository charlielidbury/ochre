import Ochr.Obs

/-!
# Self-checking mode (D185): "clean" tested at the proof's seams, not proved

The consistency proof's fact "clean" (on the proof line, `Ochr/Meaning/Steps/CleanDefs.lean`: `ValClean`, `TyClean`,
`OptTyClean`, `HintClean`, `TermClean`, `GDefClean`, `StClean`; consumed as the whole-checker fact `MachineClean`) is
an invariant of the whole mutual block. In self-checking mode (`Config.selfCheck`) the checker TESTS it where the proof
needs it, and fails with `INTERNAL [self-check] …` naming the clause if it does not hold; for a self-checking run, "the run
succeeded" then implies the fact at each seam, by the run inversion of the wrapper and the soundness lemma of the
test below (`… = true → StClean st`, by unfolding), with no induction over the block. The consistency theorem is
stated for the self-checking mode; production is the same code with the tests off (D185).

The tests are the Boolean mirrors of the `Prop`s, CLAUSE BY CLAUSE: every clause of the statement is tested and
nothing else is read, each atom test is the statement's own atom walk verbatim (`sensAny`, `rdAny`, `closAny`,
`loanMisplaced`, `refMisplaced`, `Term.valsOk`), so each soundness lemma is by unfolding. A change to a statement of
"clean" changes its test here in the same change.

The seams (`selfCheckedAt`, `selfCheckedEntry`, `selfChecked`, `selfCheckedCont`; `selfCheckHere` at a definition's check), each
standing for what the proof consumes there:
* `eval`: entry (the state, the term, the hint, the given type: the evaluation step's premises) and exit (the state,
  the value, its type, the deferred call's record: `MachineClean.eval`, `evalRetLF`);
* `checkTail`: entry (the state, the term: the tail step's premises) and exit (the state);
* a continuation's call at a leaf of `checkTail` (entry: the state, the value, the type; exit: the state): what the
  proof's `KeepsCleanFrom` premise said of every future run of a continuation, tested at the runs that happen;
* `evalMatch`'s and `evalMatchInd`'s entry (the state): the match's internal re-entries (after a projection step, an
  η in place, a generalisation), which reach no `eval`;
* `evalType`'s exit (the state, the type: a clean TYPE, no loan and no borrow anywhere);
* a definition's check (`Check.checkDef`), at its start and end (the state with the globals' clause: the block never
  writes a global, so the globals are tested where one is recorded).
-/

namespace Ochr.SelfCheck

/-! ## Atoms (verbatim the statements' walks) -/

/-- A loan or a mark (`loanAtom`). -/
def loanAtomB : Value → Bool
  | .loan _ | .gloan _ _ => true
  | _ => false

/-- A borrow type at its root (`Value.isRefV`). -/
def isRefVB : Value → Bool
  | .tRef _ => true
  | _ => false

/-- `P` at the `&`-sensitive positions (`Value.sensAny`). -/
def sensAnyB (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .tRef A => P A
  | .tInd _ ps => ps.any P
  | .ind _ _ _ ps _ => ps.any P
  | .tEq A a b => P A || P a || P b
  | _ => false

/-- `P` at the recorded capture types (`Value.rdAny`). -/
def rdAnyB (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .clo _ _ rd | .tPi _ _ rd => rd.any fun e => P e.2
  | _ => false

/-- `P` inside a closure or a Π-type (`Value.closAny`). -/
def closAnyB (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .clo cs t rd | .tPi cs t rd => Value.anyAtomList P cs || t.anyAtom P || Value.anyAtomRd P rd
  | _ => false

/-- A loan or a mark where a type is held (`Value.loanMisplaced`). -/
def loanMisplacedB (v : Value) : Bool :=
  sensAnyB (·.anyAtom loanAtomB) v || rdAnyB (·.anyAtom loanAtomB) v || closAnyB loanAtomB v

/-- A misplaced `&` (`Value.refMisplaced`, which is `sensAny isRefV`). -/
def refMisplacedB (v : Value) : Bool := sensAnyB isRefVB v

/-- An unknown at or above `n` (the negation of `∀ σ, v.hasAbs σ → σ < n`, and of `Term.absBelow n`). -/
def absAtB (n : Nat) : Value → Bool
  | .abs σ => decide (n ≤ σ)
  | _ => false

/-! ## Values, types, hints, terms, globals -/

/-- `RefOk v`. -/
def refOkB (v : Value) : Bool := !refMisplacedB v && !loanMisplacedB v

/-- `ValClean n v`. -/
def valCleanB (n : Nat) (v : Value) : Bool := !v.anyAtom (absAtB n) && refOkB v

/-- `TyClean n T`. -/
def tyCleanB (n : Nat) (T : Value) : Bool := valCleanB n T && !T.anyAtom loanAtomB && !T.hasBorrow

/-- A value Ω holds: `ValClean` and no borrow below its root. -/
def rootCleanB (n : Nat) (v : Value) : Bool := valCleanB n v && !v.borrowBelowRoot

/-- `OptTyClean n T?`. -/
def optTyCleanB (n : Nat) : Option Value → Bool
  | some T => tyCleanB n T
  | none => true

/-- `HintClean n h`: a clean type, or a deferred hint (`hintLater P ws`, D124: `⌈⋄hint(P, ws…)⌉`) of a clean type
`P` and clean arguments holding no borrow. -/
def hintCleanB (n : Nat) (h : Option Value) : Bool :=
  optTyCleanB n h || match h with
    | some (.sealed (.prim "⋄hint" (.val P :: ws))) =>
      tyCleanB n P && ws.all fun | .val w => valCleanB n w && !w.hasBorrow | _ => false
    | _ => false

mutual
/-- `Term.valsOk P`: every value embedded in the term (not inside another value) passes `P`. -/
def termValsB (P : Value → Bool) : Term → Bool
  | .val v => P v
  | .assign _ t | .succ t | .ref t => termValsB P t
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => termValsB P t && termValsB P u
  | .matchNat _ z s => termValsB P z && termValsB P s
  | .pi _ ds c => termValsListB P ds && termValsB P c
  | .fix _ _ ds c _ b => termValsListB P ds && termValsB P c && termValsB P b
  | .call f as _ => termValsB P f && termValsListB P as
  | .eq a b c | .id a b c => termValsB P a && termValsB P b && termValsB P c
  | .prim _ as | .tind _ as => termValsListB P as
  | .ctor _ _ _ ps as => termValsListB P ps && termValsListB P as
  | .matchInd _ _ arms => termValsArmsB P arms
  | _ => true
termination_by structural t => t

def termValsListB (P : Value → Bool) : List Term → Bool
  | [] => true
  | t :: ts => termValsB P t && termValsListB P ts
termination_by structural ts => ts

def termValsArmsB (P : Value → Bool) : List (Hint × Term) → Bool
  | [] => true
  | (_, t) :: ts => termValsB P t && termValsArmsB P ts
termination_by structural ts => ts
end

/-- `TermClean n t`: its unknowns below `n` (`absBelow`), its embedded values `RefOk` (`valsOk RefOk`), and no
borrow below an embedded value's root. -/
def termCleanB (n : Nat) (t : Term) : Bool :=
  !t.anyAtom (absAtB n) && termValsB refOkB t && !t.anyAtom Value.borrowBelowRoot

/-- `GDefClean n g`. -/
def gdefCleanB (n : Nat) (g : GDef) : Bool :=
  tyCleanB n g.ty && valCleanB n g.val && g.absTys.all (fun (σ, T) => decide (σ < n) && tyCleanB n T) &&
    !g.val.anyAtom loanAtomB && !g.val.borrowBelowRoot &&
    g.fn?.all fun f => termCleanB n f && !f.anyAtom loanAtomB

/-! ## States: `StClean`, clause by clause -/

/-- Ω's values (with the root clause), stored and deferred types. -/
def envCleanB (st : MState) : Bool :=
  let n := st.absTy.size
  st.env.all fun fr => fr.temps.all (rootCleanB n) && fr.binds.all fun b =>
    rootCleanB n b.val && b.ty.all (tyCleanB n) && b.lazyTy.all fun (P, ws, _) => tyCleanB n P && ws.all (rootCleanB n)

/-- The unknowns' types. -/
def absTyCleanB (st : MState) : Bool := st.absTy.all (tyCleanB st.absTy.size)

/-- The goal, the records, the counter's alignment, the [Rec] stack. -/
def smallCleanB (st : MState) : Bool :=
  let n := st.absTy.size
  st.goal.all (tyCleanB n) &&
  st.refs.all (fun (σ, r) => decide (σ < n) && tyCleanB n r && !isRefVB r && !r.hasLoanOrMark) &&
  st.etaRefs.all (fun (σ, r) => decide (σ < n) && tyCleanB n r && !isRefVB r) &&
  st.neutrals.all (fun (m, σ) => decide (σ < n) && tyCleanB n m) &&
  st.absTy.size == st.nextAbs &&
  st.recStack.all fun r => valCleanB n r.fn && !r.fn.hasBorrow && r.entries.all fun o => o.all (· < n)

/-- The globals. -/
def globalsCleanB (st : MState) : Bool := st.globals.all (gdefCleanB st.absTy.size)

/-- `StClean st` but its globals' clause (inside the block, which never writes a global). -/
def stCleanLocB (st : MState) : Bool := envCleanB st && absTyCleanB st && smallCleanB st

/-- `StClean st`. -/
def stCleanB (st : MState) : Bool := stCleanLocB st && globalsCleanB st

/-- The clauses of `StClean` a state fails, by name (the message of a failed test only; no decision reads it). -/
def stCleanFails (globals : Bool) (st : MState) : List String :=
  let n := st.absTy.size
  let chk (nm : String) (b : Bool) : List String := if b then [] else [nm]
  chk "an Ω value (clean, no borrow below its root)" (st.env.all fun fr => fr.temps.all (rootCleanB n) &&
      fr.binds.all fun b => rootCleanB n b.val) ++
    chk "a binding's stored type" (st.env.all fun fr => fr.binds.all fun b => b.ty.all (tyCleanB n)) ++
    chk "a binding's deferred type" (st.env.all fun fr => fr.binds.all fun b =>
      b.lazyTy.all fun (P, ws, _) => tyCleanB n P && ws.all (rootCleanB n)) ++
    chk "an unknown's type" (absTyCleanB st) ++
    chk "the goal" (st.goal.all (tyCleanB n)) ++
    chk "a refinement record (below the counter, a clean type)" (st.refs.all fun (σ, r) => decide (σ < n) && tyCleanB n r) ++
    chk "a refinement record (not a borrow type)" (st.refs.all fun (_, r) => !isRefVB r) ++
    chk "a refinement record (no loan or mark)" (st.refs.all fun (_, r) => !r.hasLoanOrMark) ++
    chk "an η record (below the counter, a clean type)" (st.etaRefs.all fun (σ, r) => decide (σ < n) && tyCleanB n r) ++
    chk "an η record (not a borrow type)" (st.etaRefs.all fun (_, r) => !isRefVB r) ++
    chk "a generalisation record" (st.neutrals.all fun (m, σ) => decide (σ < n) && tyCleanB n m) ++
    chk "the counter (the number of typed unknowns)" (st.absTy.size == st.nextAbs) ++
    chk "a [Rec] entry" (st.recStack.all fun r => valCleanB n r.fn && !r.fn.hasBorrow &&
      r.entries.all fun o => o.all (· < n)) ++
    (if !globals then [] else
      chk "a global (its type, value, holes)" (st.globals.all fun g => tyCleanB n g.ty && valCleanB n g.val &&
        g.absTys.all (fun (σ, T) => decide (σ < n) && tyCleanB n T)) ++
      chk "a global's value (no loan or mark, no borrow below its root)" (st.globals.all fun g =>
        !g.val.anyAtom loanAtomB && !g.val.borrowBelowRoot) ++
      chk "a function global's term (clean, no loan or mark)" (st.globals.all fun g =>
        g.fn?.all fun f => termCleanB n f && !f.anyAtom loanAtomB))

/-! ## The seams' tests -/

/-- `eval`'s entry: the state, the term, the hint, the given type. -/
def evalEntryOk (t : Term) (hint given : Option Value) (s : MState) : Bool :=
  let n := s.absTy.size
  stCleanLocB s && termCleanB n t && hintCleanB n hint && optTyCleanB n given

def evalEntryFails (t : Term) (hint given : Option Value) (s : MState) : List String :=
  let n := s.absTy.size
  stCleanFails false s ++ (if termCleanB n t then [] else ["the term"]) ++
    (if hintCleanB n hint then [] else ["the hint"]) ++ (if optTyCleanB n given then [] else ["the given type"])

/-- What every tested exit asks of the state it ends in, against the entry `s0`: clean, at a counter not lowered, at
the entry's erased flag and mode. -/
def exitStateOk (s0 s1 : MState) : Bool :=
  stCleanLocB s1 && decide (s0.absTy.size ≤ s1.absTy.size) && s1.erasedDepth == s0.erasedDepth &&
    s1.cfg.selfCheck == s0.cfg.selfCheck

def exitStateFails (s0 s1 : MState) : List String :=
  stCleanFails false s1 ++ (if decide (s0.absTy.size ≤ s1.absTy.size) then [] else ["the counter lowered"]) ++
    (if s1.erasedDepth == s0.erasedDepth then [] else ["the erased flag not the entry's"]) ++
    (if s1.cfg.selfCheck == s0.cfg.selfCheck then [] else ["the mode not the entry's"])

/-- `eval`'s exit: the state, the value (clean, no loan or mark, no borrow below its root), its type, the deferred
call's record. -/
def evalExitOk (s0 : MState) (r : Value × Option Value) (s1 : MState) : Bool :=
  let n := s1.absTy.size
  exitStateOk s0 s1 && valCleanB n r.1 && optTyCleanB n r.2 && !r.1.borrowBelowRoot && !r.1.anyAtom loanAtomB &&
    s1.callTyLater.all fun (P, ws) => tyCleanB n P && ws.all (rootCleanB n)

def evalExitFails (s0 : MState) (r : Value × Option Value) (s1 : MState) : List String :=
  let n := s1.absTy.size
  exitStateFails s0 s1 ++
    (if rootCleanB n r.1 && !r.1.anyAtom loanAtomB then [] else ["the value"]) ++
    (if optTyCleanB n r.2 then [] else ["the value's type"]) ++
    (if s1.callTyLater.all fun (P, ws) => tyCleanB n P && ws.all (rootCleanB n) then [] else ["the deferred call's record"])

/-- `checkTail`'s entry: the state, the term. -/
def tailEntryOk (t : Term) (s : MState) : Bool := stCleanLocB s && termCleanB s.absTy.size t

def tailEntryFails (t : Term) (s : MState) : List String :=
  stCleanFails false s ++ (if termCleanB s.absTy.size t then [] else ["the term"])

/-- A continuation's call at a leaf, its entry: the state, the value (Ω's root clause), the type (a clean TYPE). -/
def contEntryOk (v T : Value) (s : MState) : Bool :=
  stCleanLocB s && rootCleanB s.absTy.size v && tyCleanB s.absTy.size T

def contEntryFails (v T : Value) (s : MState) : List String :=
  stCleanFails false s ++ (if rootCleanB s.absTy.size v then [] else ["the value"]) ++
    (if tyCleanB s.absTy.size T then [] else ["the type"])

/-- `evalType`'s exit: the state, and the type a clean TYPE. -/
def typeExitOk (s0 : MState) (T : Value) (s1 : MState) : Bool := exitStateOk s0 s1 && tyCleanB s1.absTy.size T

def typeExitFails (s0 : MState) (T : Value) (s1 : MState) : List String :=
  exitStateFails s0 s1 ++ (if tyCleanB s1.absTy.size T then [] else ["the type"])

end Ochr.SelfCheck

namespace Ochr

/-! ## The seams' wrappers. Each reads the mode once, at the seam's entry: outside self-checking mode a seam costs one read
of the state and nothing else (D185's measurement), and in it the tests run. -/

/-- **A seam's test at the entry and the exit** (D185): in self-checking mode, `entryOk` of the entry state, then `x`,
then `exitOk entry result exit`, each else an internal error naming the failed clauses. Outside it, `x`. -/
@[inline] def selfCheckedAt {α : Type} (what : String) (entryOk : MState → Bool) (entryFails : MState → List String)
    (exitOk : MState → α → MState → Bool) (exitFails : MState → α → MState → List String) (x : M α) : M α :=
  get >>= fun s0 =>
    if s0.cfg.selfCheck then
      if !entryOk s0 then err s!"INTERNAL [self-check] {what}'s entry: not clean: {entryFails s0} (please report)"
      else x >>= fun r => get >>= fun s1 =>
        if !exitOk s0 r s1 then err s!"INTERNAL [self-check] {what}'s exit: not clean: {exitFails s0 r s1} (please report)"
        else pure r
    else x

/-- **A seam's test at the entry** (D185): in self-checking mode, `ok` of the entry state, else an internal error naming
the failed clauses; then `x`. Outside it, `x`. -/
@[inline] def selfCheckedEntry {α : Type} (what : String) (ok : MState → Bool) (fails : MState → List String) (x : M α) :
    M α :=
  get >>= fun s0 =>
    if s0.cfg.selfCheck && !ok s0 then err s!"INTERNAL [self-check] {what}'s entry: not clean: {fails s0} (please report)"
    else x

/-- **A seam's test at the exit** (D185): `x`; in self-checking mode (read at the entry), `ok entry result exit`, else an
internal error naming the failed clauses. Outside it, `x`. -/
@[inline] def selfChecked {α : Type} (what : String) (ok : MState → α → MState → Bool)
    (fails : MState → α → MState → List String) (x : M α) : M α :=
  get >>= fun s0 =>
    if s0.cfg.selfCheck then
      x >>= fun r => get >>= fun s1 =>
        if !ok s0 r s1 then err s!"INTERNAL [self-check] {what}'s exit: not clean: {fails s0 r s1} (please report)"
        else pure r
    else x

/-- **A test here** (D185; a definition's check, outside the hot path): in self-checking mode, `ok` of the current
state, else an internal error naming the failed clauses. -/
def selfCheckHere (what : String) (ok : MState → Bool) (fails : MState → List String) : M Unit :=
  get >>= fun s =>
    if s.cfg.selfCheck && !ok s then err s!"INTERNAL [self-check] {what}: not clean: {fails s} (please report)"
    else pure ()

/-- **A continuation's call at a leaf** (D185): the state, the value and the type handed to it at the entry, the state
at the exit. -/
@[inline] def selfCheckedCont (k : Value → Value → M Unit) (v T : Value) : M Unit :=
  selfCheckedAt "a continuation" (SelfCheck.contEntryOk v T) (SelfCheck.contEntryFails v T)
    (fun s0 _ s1 => SelfCheck.exitStateOk s0 s1) (fun s0 _ s1 => SelfCheck.exitStateFails s0 s1) (k v T)

end Ochr
