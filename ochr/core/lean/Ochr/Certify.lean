import Ochr.Obs

/-!
# Certifying mode (TRIAL `arch1`): a whole-checker fact CHECKED at the evaluation's exit, not proved

The consistency proof's fact "clean" (`Meaning/Steps/CleanDefs.lean`, `StClean`, `ValClean`, `TyClean`; the field
`MachineClean.eval`) is an invariant of the whole mutual block, proved today by an induction over all its functions.
In certifying mode (`Config.certify`) the evaluator tests it instead, at the exit of every evaluation (`eval`), against
the state it entered from (`certified`), and fails with an internal error if it does not hold. For a certifying run,
"the evaluation succeeded" then implies the fact (`Meaning/Steps/CertifyClean.lean`: the wrapper's run inversion and
the soundness of the Boolean tests below), with no induction over the block.

The tests are the Boolean mirrors of the `Prop`s, clause by clause (the names say which): they read nothing the
statements do not, so their soundness lemmas are by unfolding. The globals' clause is not tested: the block never
writes a global (`TablesGrow.globals`), so the exit's globals are the entry's, clean at a counter that only grows.
-/

namespace Ochr.Cert

/-- A loan or a mark (`Master.loanAtom`). -/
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

/-- An unknown at or above `n` (the negation of `∀ σ, v.hasAbs σ → σ < n`). -/
def absAboveB (n : Nat) (v : Value) : Bool := v.anyAtom fun
  | .abs σ => decide (n ≤ σ)
  | _ => false

/-- `ValClean n v`. -/
def valCleanB (n : Nat) (v : Value) : Bool := !absAboveB n v && !sensAnyB isRefVB v && !loanMisplacedB v

/-- `TyClean n T`. -/
def tyCleanB (n : Nat) (T : Value) : Bool := valCleanB n T && !T.anyAtom loanAtomB && !T.hasBorrow

/-- A value Ω holds: clean, no borrow below its root. -/
def rootCleanB (n : Nat) (v : Value) : Bool := valCleanB n v && !v.borrowBelowRoot

/-- `OptTyClean n T?`. -/
def optTyCleanB (n : Nat) : Option Value → Bool
  | some T => tyCleanB n T
  | none => true

/-- Ω's values, stored and deferred types (`StClean`'s first clause). -/
def envCleanB (st : MState) : Bool :=
  let n := st.absTy.size
  st.env.all fun fr => fr.temps.all (rootCleanB n) && fr.binds.all fun b =>
    rootCleanB n b.val && b.ty.all (tyCleanB n) && b.lazyTy.all fun (P, ws, _) => tyCleanB n P && ws.all (rootCleanB n)

/-- The unknowns' types (`StClean`'s second clause). -/
def absTyCleanB (st : MState) : Bool := st.absTy.all (tyCleanB st.absTy.size)

/-- The goal, the records, the counter and the [Rec] stack (`StClean`'s other clauses but the globals'). -/
def smallCleanB (st : MState) : Bool :=
  let n := st.absTy.size
  st.goal.all (tyCleanB n) &&
  st.refs.all (fun (σ, r) => decide (σ < n) && tyCleanB n r && !isRefVB r && !r.hasLoanOrMark) &&
  st.etaRefs.all (fun (σ, r) => decide (σ < n) && tyCleanB n r && !isRefVB r) &&
  st.neutrals.all (fun (m, σ) => decide (σ < n) && tyCleanB n m) &&
  st.absTy.size == st.nextAbs &&
  st.recStack.all fun r => valCleanB n r.fn && !r.fn.hasBorrow && r.entries.all fun o => o.all (· < n)

/-- `StClean st` but its globals' clause. -/
def stCleanLocB (st : MState) : Bool := envCleanB st && absTyCleanB st && smallCleanB st

/-- The evaluation's own part of the exit's test: the value, the type, the deferred call's record, the counter not
lowered, the entry's erased flag. -/
def evalValueOk (s0 : MState) (r : Value × Option Value) (s1 : MState) : Bool :=
  let n := s1.absTy.size
  valCleanB n r.1 && optTyCleanB n r.2 && !r.1.borrowBelowRoot && !r.1.anyAtom loanAtomB &&
  (s1.callTyLater.all fun (P, ws) => tyCleanB n P && ws.all (rootCleanB n)) &&
  decide (s0.absTy.size ≤ n) && s1.erasedDepth == s0.erasedDepth

/-- **The evaluation's exit, from the entry `s0`** (`MachineClean.eval`'s postcondition and `evalRetLF`, and what the
anchor needs of the exit): a clean state at a counter not lowered and at the entry's erased flag; a clean value holding
no loan, no mark and no borrow below its root; a clean type; the deferred call's record clean. At `lvl` below 4 (for
measuring only) a part: 1 the evaluation's own part, 2 and the small tables, 3 and the unknowns' types. -/
def evalExitPart (lvl : Nat) (s0 : MState) (r : Value × Option Value) (s1 : MState) : Bool :=
  evalValueOk s0 r s1 && (lvl < 2 || smallCleanB s1) && (lvl < 3 || absTyCleanB s1) && (lvl < 4 || envCleanB s1)

end Ochr.Cert

namespace Ochr

/-- **Certifying mode's seam**: run `x`; in certifying mode (`Config.certify`, read at the entry), test `ok entry result exit` and fail
with an internal error if it is false. Outside certifying mode, `x` itself. -/
@[inline] def certified {α : Type} (what : String) (ok : MState → α → MState → Bool) (x : M α) : M α :=
  get >>= fun s0 => x >>= fun r => get >>= fun s1 =>
    if s0.cfg.certify != 0 && !ok s0 r s1 then err s!"INTERNAL [certify] {what}: the exit is not clean (please report)"
    else pure r

end Ochr
