import Ochr.Meaning.Steps.Statements
import Ochr.Examples.Nat
import Ochr.Examples.List

/-!
# `movedPlace` can return a parent through which the place now exists (built)

docs/31 D41 (fifth lead, 2026-11-21). `Machine.movedPlace q` re-roots the parent `p` of a missing
place `q` first. When a strict prefix of `p` holds a live fill, that inner call accesses the prefix
whole, which ends the borrow and gives the prefix its content back, and then asks for `p` again,
which now exists. The outer call does not ask for `q` again: if `p` holds a constructor value (no
fill, no unknown, no sealed program) it returns `p`, though `q` exists through it. Its other branches
(a filled parent, an unknown, a sealed program) all ask for `q` again.

On the checker's own state at the end of `LentAt`'s first arm, where `c` is lent whole to `rr`
(`c = lent_2 loan_2`, `rr = borrow_2 MkOut(MkIn(σ0, σ1), σ2)`), `movedPlace((c.0).0)` returns `c.0`,
which then holds `MkIn(σ0, σ1)`, and `(c.0).0` exists (`#guard`s below). So the drop's statement
(`movedPlace_step_stmt`: the place returned exists, or is a prefix holding `⊥` or `⋆`) is false at
this state for a place at the join's grain (its leaf `reRoot_created` was false, and went with D94).

The join does not reach it here: the arm that lends `c` uses `c` whole, so the join moves `c` whole
(K1(g)) and `LentRead` is rejected while `NotLentRead`, the same program without the lending, is
accepted (dropping only `(c.0).0`). A lending before the match is ended by the entry's access of the
captured place. No accepted program is known on which the join reaches the case.

Main's D94 (8035f7ed) changed `movedPlace`: it returns the place whenever the place exists after
refining, generalising and accessing. On the same state it now returns `(c.0).0` (`#guard`s below),
and the drop is of the place, as the reference's. Main's `ReturnedBorrows.JoinPlaces.LentTail`
reaches the shape at a join (tail position, `c` lent whole).
-/

open Ochr.Test

ochr ReRootExists uses Nats, Lists {
  inductive In := MkIn(a : List(Nat), b : List(Nat))
  inductive Out := MkOut(i : In, z : List(Nat))
  def Whole (x : &Out) : &Out := x
  def LentAt (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) (us : List(Nat)) (vs : List(Nat)) (ws : List(Nat)) : Unit := (
    let k = Z;
    let c = MkOut(MkIn(xs, ys), zs);
    let e = MkOut(MkIn(us, vs), ws);
    let rr = Whole(&e);
    match k { Z => (rr := Whole(&c); ()), S m => (let a = (c.0).0; ()) };
    ())
  -- the arm that lends `c` uses it whole: the join moves `c` whole (K1(g))
  reject def LentRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) (us : List(Nat)) (vs : List(Nat)) (ws : List(Nat)) : List(Nat) := (
    let k = Z;
    let c = MkOut(MkIn(xs, ys), zs);
    let e = MkOut(MkIn(us, vs), ws);
    let rr = Whole(&e);
    match k { Z => (rr := Whole(&c); ()), S m => (let a = (c.0).0; ()) };
    (c.0).1)
  -- control: without the lending only `(c.0).0` is moved
  -- merge1 (D183): REJECTED now ("[Read] rr was moved out or its borrow ended"), as main's `JoinPlaces.NotLentRead`: the
  -- non-tail match on the known `k` is its block's call, whose entry ends `rr`'s borrow (D90's gap EK, D183's class 2)
  reject def NotLentRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) (us : List(Nat)) (vs : List(Nat)) (ws : List(Nat)) : List(Nat) := (
    let k = Z;
    let c = MkOut(MkIn(xs, ys), zs);
    let e = MkOut(MkIn(us, vs), ws);
    let rr = Whole(&e);
    match k { Z => (rr := Whole(&e); ()), S m => (let a = (c.0).0; ()) };
    (c.0).1)
}

namespace Ochr.Meaning.Regress.ReRootExists
open Ochr Ochr.Meaning Ochr.Meaning.Steps

-- merge2 (D187), R1: the guards that stood here read the checker's state at the end of `LentAt`'s first arm RUN IN
-- PLACE, in the outer frame (`c` lent whole to `rr`), and ran `movedPlace((c.0).0)` on it. D187 removed the in-place
-- arm runs: each arm is checked as the block's body in the block's frame, where `c` and `rr` are the block's parameters
-- (`rr`, taken by `&`, is named `&rr`), so that state no longer occurs and the guards were deleted with what existed
-- only for them (`valOf`, `lentWhole`, `armSt`, `cIdx`, `c0`, `c00`, `after`). The program pins above stand.

end Ochr.Meaning.Regress.ReRootExists
