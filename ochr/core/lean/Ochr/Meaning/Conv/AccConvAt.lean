import Ochr.Meaning.Conv.ConvAt
import Ochr.Meaning.Conv.Probe

/-!
# The acceptance test of `ConvAt` at real accepted programs (conv3, 2026-12-01; the brief's task 2)

Three accepted programs whose check compares two globals by [Conv-fun]:
- `EF`: two globals of `Π(n : Nat). Nat` (one binding a local before returning `Z`) compared by `Eq` in a declared type;
- `EW`: two globals of `Π(x : &Nat). Unit` writing their borrow parameter (one twice), so the observation has a CELL;
- `UV`: a global as an argument whose parameter's type names another global (`P6(H, refl)`: [Call-type] evaluates
  `Eq(Π(m : Nat). Nat, H, F)`).

The guards run the machine from the state at `Hole` (a typed check after the globals; the hole's state) and replay
`convFnRun`'s own code up to the generic call point (`genPrefix`, `genPoint`, copied from Machine.lean without its
private wrappers, so the call point is observable), then check each clause the named facts state there:
- `GenRunG`'s `GenPoint` (the temporaries end with the head and the generic arguments, one frame, the stack, the
  globals and the tail flag kept, the unknowns grown, the plain mode), and finding (vi): `callFn` handed `none` and
  handed the global's type make the same run (`sameCall`);
- `GenOk`'s observations: both sides' observations and cells, and `conv` on them, as the real run answers;
- `GenPtG`'s doubt (the environment replaced, the caller's records kept): the records and types the generic state
  keeps hold no loan (WF11) and name only unknowns below the counter (WF6), so nothing they hold points into the
  discarded environment;
- `CurApartG`: vacuous at these runs (the function under check is not recursive: the stack is empty); exercised in
  `AttackCur.lean`;
- the whole comparison keeps names only (`NamesKept`'s content);
- (task 4) `ERC`: two globals returning closures; the comparison of the first-order pair observes CLOSURES (finding
  (v): the first-order class is not closed under observations).
-/

open Ochr Ochr.Test Ochr.Meaning.Conv

ochr ConvAcc uses Nats, Fixtures {
  def F (n : Nat) : Nat := Z
  def H (n : Nat) : Nat := (let k = S(n); Z)
  def EF : Eq(Π(n : Nat). Nat, F, H) := refl
  def W1 (x : &Nat) : Unit := (*x := Z; ())
  def W2 (x : &Nat) : Unit := (*x := S(Z); *x := Z; ())
  def EW : Eq(Π(x : &Nat). Unit, W1, W2) := refl
  def P6 (x : Π(m : Nat). Nat) (e : Eq(Π(m : Nat). Nat, x, F)) : Nat := Z
  def UV : Nat := P6(H, refl)
  def RC1 (n : Nat) : (Π(k : Nat). Nat) := λ(k : Nat) : Nat => clone(n)
  def RC2 (n : Nat) : (Π(k : Nat). Nat) := (let m = clone(n); (λ(k : Nat) : Nat => clone(m)))
  def ERC : Eq(Π(n : Nat). (Π(k : Nat). Nat), RC1, RC2) := refl
  inductive Li (A : Type) := Nil | Cons(h : A, t : Li(A))
  def NilF (k : Nat) : Li(Nat) := Nil
  def NilG (k : Nat) : Li(Nat) := Nil[Nat]
  def ENil : Eq(Π(k : Nat). Li(Nat), NilF, NilG) := refl
  def Hole (n : Nat) : Nat := ?
}

namespace Ochr.Meaning.Conv.Acc
open Ochr

/-- The state at `Hole`: a typed check after the globals. -/
def stT : MState :=
  let r := Ochr.Test.runWith (some Prelude) "ConvAcc" ConvAcc { recordStates := true } (located := true)
  match r.rows.find? (·.name == "Hole") with
  | some row => (row.trace.toList.filterMap fun
      | .state _ false _ st => some st | _ => none).getLast?.getD default
  | none => default

def fuelG : Nat := 100000

def tyOf (n : String) : Value := ((stT.globals.find? (·.name == n)).map (·.ty)).getD .bot

/-- `convFnRun`'s code up to the generic arguments held in frame 0 (Machine.lean `convFnRun`, without `privately`). -/
def genPrefix (fuel' : Nat) (f g pf : Value) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term) :
    M (Array Value × Array (Option Value) × Option Nat × Array Bool × DeclInfo) := do
  modify fun s => { s with env := #[{}], obsFrame := none, convStack := (f, g) :: s.convStack }
  Ochr.pushFrame
  let rd := match pf with | .tPi _ _ rd => rd | _ => []
  Ochr.pushCaps fuel' cs rd
  let (pds, cd) ← Ochr.paramDecls fuel' cs rd hs ds c
  let mut args := #[]
  let mut argTys := #[]
  for ((d, h), pd) in (ds.zip hs).zip pds do
    let A ← Ochr.evalType fuel' d
    let w ← match A with
      | .tRef T =>
        let c ← Ochr.absAt fuel' pd.deref T
        let l ← Ochr.freshLoan
        Ochr.modifyFrame 0 fun fr => { fr with binds := fr.binds.push { hint := ⟨s!"{h.name}°"⟩, ty := some T, val := .loan l } }
        pure (Value.borrow l c)
      | _ => if ← Ochr.isPropV fuel' A then pure Value.proof else Ochr.absAt fuel' pd A
    let pd' ← Ochr.refineDecl pd
    Ochr.pushBind h (some A) w pd'.isProof pd'
    args := args.push w
    argTys := argTys.push (some A)
  discard Ochr.popFrameRaw
  for (w, A) in args.zip argTys do Ochr.pushTemp w A "convFnRun"
  let σw? ← match pf with
    | .tPi _ (.pi _ _ (.ref _)) _ =>
      match ← Ochr.callType fuel' pf args (args.map fun _ => none) with
      | .tRef T => some <$> Ochr.freshAbsR fuel' T
      | _ => pure none
    | _ => pure none
  pure (args, argTys, σw?, pds.toArray.map (· == DeclInfo.ref .unit), cd)

/-- `obs`'s code up to the call point, for the function `fv` (under `withRuntime`'s mode). -/
def genPoint (fuel' : Nat) (fv : Value) (argTys : Array (Option Value)) : M Unit := do
  modify fun s => { s with erasedDepth := 0, copying := false }
  let fT ← Ochr.funType? fuel' fv none
  let ws ← Ochr.popTemps argTys.size
  Ochr.pushTemp fv fT "convFnRun"
  for (w, A) in ws.zip argTys do Ochr.pushTemp w A "convFnRun"

/-- The generic state for comparing globals `a`, `b`, and the call point of `x`. -/
def callPoint (a b x : String) : Option (MState × MState × Array Value × Array (Option Value) × Option Nat ×
    Array Bool × DeclInfo) :=
  match tyOf a with
  | .tPi cs (.pi hs ds c) rd =>
    let pf := Value.tPi cs (.pi hs ds c) rd
    match runMachine (genPrefix fuelG (.gfn a) (.gfn b) pf cs hs ds c) stT 1000000 with
    | (.ok (args, tys, σw?, fills, cd) stg, _) =>
      match runMachine (genPoint fuelG (.gfn x) tys) stg 1000000 with
      | (.ok () stc, _) => some (stg, stc, args, tys, σw?, fills, cd)
      | _ => none
    | _ => none
  | _ => none

def isLoanAtom : Value → Bool := fun | .loan _ => true | _ => false

/-- `GenPoint`'s clauses at the call point of `x` (from `stT`), and the records it keeps hold no loan and name only
unknowns below the counter. -/
def genPointOk (a b x : String) : Bool :=
  match callPoint a b x with
  | some (_, stc, args, _, _, _, _) =>
    (match stc.env.back? with
      | some fr => fr.temps.toList.drop (fr.temps.size - args.size - 1) == (Value.gfn x :: args.toList)
      | none => false) &&
    stc.env.size == 1 && stc.recStack.length == stT.recStack.length && stc.globals.length == stT.globals.length &&
    stT.absTy.size ≤ stc.absTy.size && stT.nextLoan ≤ stc.nextLoan && stc.tailNext == stT.tailNext &&
    !stc.headEval && !stc.inPlace && !stc.copying &&
    stc.absTy.toList.all (fun T => !T.anyAtom isLoanAtom) &&
    stc.refs.all (fun (σ, r) => decide (σ < stc.absTy.size) && !r.anyAtom isLoanAtom) &&
    (match stc.goal with | some g => !g.anyAtom isLoanAtom | none => true)
  | none => false

/-- `callFn` from the call point, as `convFnRun` calls it (`fT = none`) or as `CallFnG` states it (the global's type):
the result, the type and the state after. -/
def callAt (a b x : String) (handed : Bool) : Option (Value × Option Value × MState) :=
  match callPoint a b x with
  | some (_, stc, args, tys, _, fills, cd) =>
    let fT := if handed then (stc.globals.find? (·.name == x)).map (·.ty) else none
    match runMachine (Ochr.callFn fuelG false fT args.size (args.map fun _ => none) false none none cd fills) stc
        1000000 with
    | (.ok (r, R) st', _) => some (r, R, st')
    | _ => none
  | none => none

/-- Finding (vi): the two runs are one run (result, type, environment, unknowns, counters). -/
def sameCall (a b x : String) : Bool :=
  match callAt a b x false, callAt a b x true with
  | some (r, R, s), some (r', R', s') =>
    r == r' && R == R' && Env.values s.env == Env.values s'.env && s.absTy == s'.absTy &&
      s.nextLoan == s'.nextLoan && s.nextAbs == s'.nextAbs
  | _, _ => false

/-- The observation of `x`'s generic call (`obsTail` after `callFn`) and its cells. -/
def obsOf (a b x : String) : Option (Value × List Value) :=
  match callPoint a b x with
  | some (_, stc, args, _, σw?, fills, cd) =>
    match runMachine (do
        let (r, R) ← Ochr.callFn fuelG false none args.size (args.map fun _ => none) false none none cd fills
        obsTail fuelG r R σw?) stc 1000000 with
    | (.ok o _, _) => some o
    | _ => none
  | none => none

/-- The comparison from `stT` answers `true` and keeps all but names. -/
def convKeeps (a b : String) : Bool :=
  match runMachine (Ochr.conv fuelG (.gfn a) (.gfn b)) stT 1000000 with
  | (.ok true st', _) => Env.values st'.env == Env.values stT.env && st'.goal == stT.goal && st'.refs == stT.refs &&
      st'.recStack.length == stT.recStack.length && st'.convStack == stT.convStack && stT.absTy.size ≤ st'.absTy.size &&
      (st'.absTy.extract 0 stT.absTy.size) == stT.absTy && stT.nextLoan ≤ st'.nextLoan
  | _ => false

-- the hole's state: plain mode, no tail flag, no function under check on the stack (`CurApartG` vacuous here)
#guard !stT.headEval && !stT.inPlace && !stT.copying && !stT.tailNext && stT.recStack.isEmpty
-- `EF`, `UV`: `F` against `H`; `EW`: `W1` against `W2`
#guard convKeeps "F" "H" && convKeeps "H" "F" && convKeeps "W1" "W2"
#guard genPointOk "F" "H" "F" && genPointOk "F" "H" "H" && genPointOk "W1" "W2" "W1" && genPointOk "W1" "W2" "W2"
#guard sameCall "F" "H" "F" && sameCall "F" "H" "H" && sameCall "W1" "W2" "W1" && sameCall "W1" "W2" "W2"
-- the observations: `Z` and no cell; `()` and the one cell holding `Z` (W2's first write overwritten), alike
#guard obsOf "F" "H" "F" == some (.zero, []) && obsOf "F" "H" "H" == some (.zero, [])
#guard (obsOf "W1" "W2" "W1").map (·.2) == some [.zero] && (obsOf "W1" "W2" "W2").map (·.2) == some [.zero]
#guard (obsOf "W1" "W2" "W1").map (·.1) == (obsOf "W1" "W2" "W2").map (·.1)
-- task 4, finding (v) at a real accepted program: `ERC` compares two first-order values (two globals) and its generic
-- observations are CLOSURES: values without code are not closed under observations, so N3 for them needs N3 at code
-- (`ObsQG` fails at the first-order class; `CodeAt.convAt_merged` takes the class of values the checker holds)
-- an unchecked generic run records a constructor value's parameters too (`NilF`'s `Nil` against `NilG`'s `Nil[Nat]`)
#guard match obsOf "NilF" "NilG" "NilF", obsOf "NilF" "NilG" "NilG" with
  | some (.ind _ _ _ ps _, _), some (.ind _ _ _ qs _, _) => ps.length == 1 && ps == qs
  | _, _ => false
#guard convKeeps "RC1" "RC2" && genPointOk "RC1" "RC2" "RC1" && sameCall "RC1" "RC2" "RC2"
#guard match obsOf "RC1" "RC2" "RC1", obsOf "RC1" "RC2" "RC2" with
  | some (.clo _ _ _, []), some (.clo _ _ _, []) => true
  | _, _ => false

end Ochr.Meaning.Conv.Acc
