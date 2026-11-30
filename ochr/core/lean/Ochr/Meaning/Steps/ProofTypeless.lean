import Ochr.Meaning.Steps.ProofMatchArm

/-!
# A proof with no type in a run without checking: the survey (lead59, 2026-11-30; docs/31 D339)

The ruling RULING-TYPELESS-EQUATION on D338: the model reads a typeless slot holding `⋆` at `prop True` (one function,
`typelessTy`), and the wrapper's clause R4 becomes the equation `w → T? = none → r.2.m = typelessTy v`. Before the
change, the survey: every place the checker returns `⋆` without a type or puts it in a typeless slot or temporary, and
every consumer of such a `⋆`, each as a definition accepted at its own check and then run IN PLACE (untyped) from
another definition.
-/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMSurv {
  -- D157 (main, merged by lead60): every producer `D_i` (and `E2`) is an unannotated match on a proof of a
  -- non-subsingleton outside tail position, now REJECTED at its definition ("annotate …"), so no accepted program runs
  -- one in place and every `C_i` (and `F2`) is rejected for want of it. The survey below is a RECORD about a checker
  -- that no longer exists; D158 makes a typeless `let` an internal error in every run besides (`Units.LetDoor` on main).
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive U1 : Prop := MkU1(t : True)
  inductive SigU : Type := MkSigU(n : Nat, p : U1)
  inductive SigP (P : Prop) : Type := MkSigP(n : Nat, p : P)
  def LemU (u : U1) : True := match u { MkU1(t) => t, }
  def FunU (u : U1) : Nat := Z
  reject def D1 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; match q { MkU1(t) => S(Z), })
  reject def C1 (u : Nat) : Nat := D1(inl(refl))
  reject def D2 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; let k = q.0; Z)
  reject def C2 (u : Nat) : Nat := D2(inl(refl))
  reject def D3 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; let k = LemU(q); Z)
  reject def C3 (u : Nat) : Nat := D3(inl(refl))
  reject def D4 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; FunU(q))
  reject def C4 (u : Nat) : Nat := D4(inl(refl))
  reject def D5 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; let s = MkSigU(Z, q); Z)
  reject def C5 (u : Nat) : Nat := D5(inl(refl))
  reject def D6 (h : Or2(True, True)) : Nat := (let q = match h { inl(a) => MkU1(a), inr(b) => MkU1(b), }; let s = MkSigP(Z, q); Z)
  reject def C6 (u : Nat) : Nat := D6(inl(refl))
  reject def D7 (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Nat := (let q = match h { inl(a) => a, inr(b) => b, }; J(Nat, n, Z, λ(k : Nat) : Type => Nat, q, S(Z)))
  reject def C7 (u : Nat) : Nat := D7(Z, inl(refl))
  reject def D8 (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Nat := (let q = match h { inl(a) => a, inr(b) => b, }; let c : Eq(Nat, n, Z) = (rewrite q in refl); Z)
  reject def C8 (u : Nat) : Nat := D8(Z, inl(refl))
  reject def D9 (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Nat := (let q = match h { inl(a) => a, inr(b) => b, }; let c = symm(q); let d = trans(q, c); let e = cong(λ(x : Nat) : Nat => S(x), q); Z)
  reject def C9 (u : Nat) : Nat := D9(Z, inl(refl))
  inductive ExA : Prop := W(n : Nat)
  reject def E2 (h : ExA) : Nat := (let q = match h { W(n) => MkU1(refl), }; let k = q.0; Z)
  reject def F2 : Nat := E2(W(Z))
}

namespace Ochr.Meaning.Steps.ProofTypelessG

open Ochr

def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "PMSurv" PMSurv {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

/-- D157's message. -/
def ann : String := "annotate a match on a proof outside tail position (let x : T = match p {…})"

-- D157: every producer rejected at its definition, every call in place for want of it (before: every definition
-- accepted, every call in place accepted but `C2` and `F2`, the fault of completeness `q.0`)
#guard verdicts.filter (fun r => r.2 != "accepted") ==
  [("D1", ann), ("C1", "unknown constant D1"), ("D2", ann), ("C2", "unknown constant D2"), ("D3", ann),
   ("C3", "unknown constant D3"), ("D4", ann), ("C4", "unknown constant D4"), ("D5", ann), ("C5", "unknown constant D5"),
   ("D6", ann), ("C6", "unknown constant D6"), ("D7", ann), ("C7", "unknown constant D7"), ("D8", ann),
   ("C8", "unknown constant D8"), ("D9", ann), ("C9", "unknown constant D9"), ("E2", ann), ("F2", "unknown constant E2")]

/-- The deep log of a definition's check (every evaluation at call depth above 0, private copies included). -/
def deepS (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "PMSurv" PMSurv { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- Every binding of the top frame, at every deep state. -/
def deepBinds (nm : String) : List Binding :=
  (deepS nm).flatMap fun e => match e with
    | .deep _ _ st => (st.env.toList.getLast?.map (·.binds.toList)).getD []
    | _ => []

/-- A binding named `x` holds `⋆` with neither a stored nor a deferred type, somewhere in the in-place run. -/
def typelessAt (nm x : String) : Bool :=
  (deepBinds nm).any fun b => b.hint.name == x && b.val == .proof && b.ty.isNone && b.lazyTy.isNone

/-- Some temporary holds `⋆` with no stored type, somewhere in the in-place run. -/
def typelessTemp (nm : String) : Bool :=
  (deepS nm).any fun e => match e with
    | .deep _ _ st => st.env.toList.any fun fr =>
        (fr.temps.toList.zip fr.tempTys.toList).any fun (v, T) => v == .proof && T.isNone
    | _ => false

/-! ### The producers: where a `⋆` with no type enters a slot

(P1) the untyped match on a proof (`q`, every `D_i` run in place); (P2) a read of a typeless binding (D338's `C2`);
(P3) `symm`, `trans`, `cong` of a typeless proof (their untyped clauses' last lines: `c`, `d`, `e` in `C9`); (P4) a
typeless `⋆` held as a TEMPORARY with no stored type, as a call's argument (`LemU(q)` in `C3`, `FunU(q)` in `C4`) and
a constructor's field (`MkSigU(Z, q)`, `MkSigP(Z, q)` in `C5`, `C6`). -/
-- D157: flipped (before: each of these held a typeless `⋆`; the argument of `LemU`'s call a typeless temporary)
#guard ["C1", "C3", "C4", "C5", "C6", "C7", "C8", "C9"].all fun nm => !typelessAt nm "q"
#guard ["c", "d", "e"].all fun x => !typelessAt "C9" x
#guard !typelessTemp "C3"

/-! ### The consumers (each a definition accepted at its own check, then run in place)

A large elimination on the typeless `q` (`C1`, `U1` a subsingleton), `q` as a lemma's proof argument (`C3`) and a data
function's (`C4`), `q` stored in a data constructor's proof field, with no parameter and with a parameter it determines
(`C5`, `C6`: D156's doors at a typeless `⋆` pass), `J` with `q` as the equation and a DATA motive (`C7`), `rewrite`
with `q` as the equation (`C8`), `symm`/`trans`/`cong` of `q` (`C9`): ALL ACCEPTED. A positional field of `q` (`q.0`,
`C2`, and the smallest, `F2`): REJECTED, "q is not known to be of an inductive type", where the definition itself
(`D2`, `E2`) is accepted: a FAULT OF COMPLETENESS (docs/31 D339). -/

end Ochr.Meaning.Steps.ProofTypelessG

/-! ### An ANNOTATED match on a proof run without checking (the orchestrator's question on D157)

`E3` is `E2` with the `let` annotated. In the unchecked run the `let` wants its right-hand side's type, so the
ascription is entered with the type wanted; `Machine.evalCore`'s `.ascribe u A` unchecked branch evaluates `A` and then
runs `eval fuel' false u (some A')` with NO `demand`, and `evalAt` clears `wantTy` at every entry: the inner match is
entered with the type NOT wanted (R4 is vacuous there), returns `⋆` with no type, and the ascription returns it at
`A'`. So `q` is bound at `U1` and `q.0` works: `F3` accepted. -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMW {
  inductive U1 : Prop := MkU1(t : True)
  inductive ExA : Prop := W(n : Nat)
  def E3 (h : ExA) : Nat := (let q : U1 = match h { W(n) => MkU1(refl), }; let k = q.0; Z)
  def F3 : Nat := E3(W(Z))
}

namespace Ochr.Meaning.Steps.ProofTypelessG

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMW" PMW {} (located := false)).allAsExpected

/-- The deep entries and exits of `F3`'s check: exit or entry, what is in flight, whether the type is wanted. -/
def deepW : List (Bool × Option (Value × Option Value) × Bool) :=
  let r := Ochr.Test.runWith (some Prelude) "PMW" PMW { recordDeep := true, recordDeepPrivate := true } (located := true)
  match r.rows.find? (·.name == "F3") with
  | some row => row.trace.toList.filterMap fun e => match e with
      | .deep ex fl st => some (ex, fl, st.wantTy)
      | _ => none
  | none => []

-- the ascription entered with the type WANTED; the annotation evaluated; the inner match entered with it NOT wanted and
-- leaving `⋆` with no type; the ascription leaving `⋆` at `U1`
#guard match deepW with
  | _ :: (false, none, true) :: (false, none, false) :: (true, some (.tInd "U1" [], _), _) ::
      (false, none, false) :: (true, some (.proof, none), _) :: (true, some (.proof, some (.tInd "U1" [])), _) :: _ => true
  | _ => false

end Ochr.Meaning.Steps.ProofTypelessG
