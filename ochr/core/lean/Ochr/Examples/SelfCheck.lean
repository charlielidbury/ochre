import Ochr.Check

/-! # D185, the self-checking mode: attacks from the core

Hand-built states, each NOT clean at one clause of "clean" (the proof line's `StClean`, `TermClean`, `HintClean`,
`GDefClean`), run through the seam that tests it. With the mode on (`cfg.selfCheck`), each is refused by the self-check
error naming the clause; with it off, each run is as it was without D185 (the tests are not there). The clauses the
proof line's earlier Boolean mirrors missed come first: a refinement's and an η record's "not a borrow type", a global
value's "no loan or mark", a function global's term. -/

open Ochr

namespace Ochr.SelfCheckAttacks

/-- A run's error message, or `ok`. -/
def outcome {α : Type} (r : Except String α) : String :=
  match r with
  | .ok _ => "ok"
  | .error m => m

/-- The self-check error naming the clause `clause` at the seam `seam`. -/
def refusedAt {α : Type} (seam clause : String) (r : Except String α) : Bool :=
  let m := outcome r
  ("INTERNAL [self-check] " ++ seam).isPrefixOf m && (m.splitOn clause).length > 1

/-- One unknown, at `Nat`; the mode as given. -/
def base (on : Bool) : MState := { nextAbs := 1, absTy := #[.tNat], cfg := { selfCheck := on } }

/-- An evaluation of `0` (reads nothing of the state). -/
def ev (st : MState) (t : Term := .val .zero) (hint : Option Value := none) : Except String (Value × Option Value) :=
  runM (eval 1000 true t hint) st

/-- A tail check of `0` with a continuation that does nothing. -/
def tl (st : MState) : Except String Unit := runM (checkTail 1000 (.val .zero) fun _ _ => pure ()) st

/-- A definition's check: the constant `c : Nat := 0`. -/
def cdef (st : MState) : Except String Unit :=
  runM (checkDef { name := "c", hs := [], doms := [], cod := .nat, body := .val .zero }) st

-- the clauses the earlier mirrors missed
def refsRef (on : Bool) : MState := { base on with refs := [(0, .tRef .tNat)] }
#guard refusedAt "eval's entry" "a refinement record (not a borrow type)" (ev (refsRef true))
#guard outcome (ev (refsRef false)) == "ok"
def etaRef (on : Bool) : MState := { base on with etaRefs := [(0, .tRef .tNat)] }
#guard refusedAt "eval's entry" "an η record (not a borrow type)" (ev (etaRef true))
#guard outcome (ev (etaRef false)) == "ok"
def gLoan (on : Bool) : MState := { base on with globals := [{ name := "g", ty := .tNat, fn? := none, val := .succ (.loan 3) }] }
#guard refusedAt "a definition's start" "a global's value (no loan or mark" (cdef (gLoan true))
#guard outcome (cdef (gLoan false)) == "ok"
def gTerm (on : Bool) : MState :=
  { base on with globals := [{ name := "g", ty := .tPi [] (.pi [] [] .nat) [], fn? := some (.val (.abs 7)),
                               val := .gfn "g" }] }
#guard refusedAt "a definition's start" "a function global's term" (cdef (gTerm true))
#guard outcome (cdef (gTerm false)) == "ok"

-- Ω, the types, the records, the counter, the [Rec] stack
def omegaBorrow (on : Bool) : MState :=
  { base on with env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := .succ (.borrow 0 .zero) }] }] }
#guard refusedAt "eval's entry" "an Ω value" (ev (omegaBorrow true))
#guard outcome (ev (omegaBorrow false)) == "ok"
def tempBorrow (on : Bool) : MState := { base on with env := #[{ temps := #[.succ (.borrow 0 .zero)] }] }
#guard refusedAt "checkTail's entry" "an Ω value" (tl (tempBorrow true))
#guard outcome (tl (tempBorrow false)) == "ok"
def storedLoan (on : Bool) : MState :=
  { base on with env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tEq .tNat (.loan 1) .zero), val := .proof }] }] }
#guard refusedAt "eval's entry" "a binding's stored type" (ev (storedLoan true))
#guard outcome (ev (storedLoan false)) == "ok"
def lazyBorrow (on : Bool) : MState :=
  { base on with env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := .zero,
                                         lazyTy := some (.tNat, [.succ (.borrow 0 .zero)], 0) }] }] }
#guard refusedAt "eval's entry" "a binding's deferred type" (ev (lazyBorrow true))
#guard outcome (ev (lazyBorrow false)) == "ok"
def absLoan (on : Bool) : MState := { base on with absTy := #[.succ (.loan 1)] }
#guard refusedAt "eval's entry" "an unknown's type" (ev (absLoan true))
#guard outcome (ev (absLoan false)) == "ok"
def goalBorrow (on : Bool) : MState := { base on with goal := some (.borrow 0 .tNat) }
#guard refusedAt "checkTail's entry" "the goal" (tl (goalBorrow true))
def refsAbove (on : Bool) : MState := { base on with refs := [(5, .zero)] }
#guard refusedAt "eval's entry" "a refinement record (below the counter" (ev (refsAbove true))
#guard outcome (ev (refsAbove false)) == "ok"
def refsMark (on : Bool) : MState := { base on with refs := [(0, .gloan 2 .zero)] }
#guard refusedAt "eval's entry" "a refinement record (no loan or mark)" (ev (refsMark true))
#guard outcome (ev (refsMark false)) == "ok"
def neutralAbove (on : Bool) : MState := { base on with neutrals := [(.sealed (.val .zero), 4)] }
#guard refusedAt "eval's entry" "a generalisation record" (ev (neutralAbove true))
#guard outcome (ev (neutralAbove false)) == "ok"
def counterOff (on : Bool) : MState := { base on with nextAbs := 2 }
#guard refusedAt "eval's entry" "the counter" (ev (counterOff true))
#guard outcome (ev (counterOff false)) == "ok"
def recBorrow (on : Bool) : MState := { base on with recStack := [{ fn := .borrow 0 .zero, entries := #[], cands := [], uid := 0 }] }
#guard refusedAt "eval's entry" "a [Rec] entry" (ev (recBorrow true))
#guard outcome (ev (recBorrow false)) == "ok"

-- the evaluation's own premises: the term, the hint, the given type
#guard refusedAt "eval's entry" "the term" (ev (base true) (.val (.abs 9)))
#guard refusedAt "eval's entry" "the hint" (ev (base true) (.val .zero) (some (.loan 1)))
#guard outcome (ev (base false) (.val .zero) (some (.loan 1))) == "ok"
-- a clean deferred hint (`hintLater`) passes; one whose argument holds a borrow does not
#guard outcome (ev (base true) (.val .zero) (some (hintLater (.tPi [] (.pi [⟨"x"⟩] [.nat] .nat) []) #[.zero]))) == "ok"
#guard refusedAt "eval's entry" "the hint"
  (ev (base true) (.val .zero) (some (hintLater (.tPi [] (.pi [⟨"x"⟩] [.nat] .nat) []) #[.borrow 0 .zero])))

-- controls: a clean state passes every seam, and the mode off is the mode absent
#guard outcome (ev (base true)) == "ok" && outcome (tl (base true)) == "ok" && outcome (cdef (base true)) == "ok"
#guard outcome (ev (base true)) == outcome (ev (base false))

end Ochr.SelfCheckAttacks
