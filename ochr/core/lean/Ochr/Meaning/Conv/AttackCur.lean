import Ochr.Meaning.Conv.Probe

/-!
# Attacks on `CurApartG`: the function under check against another function (conv3, 2026-12-01)

`ConvAt.CurApartG` (a checker fact): at a state tied to the function under check, a successful generic observation of
two DIFFERENT globals names neither the function under check. Needed because the induction hypothesis is not
available at its generic call (its meaning is a member only below the rank bound). Verdicts and reasons asserted by
the build. A `reject def` here that the checker ACCEPTED would identify the function under check with another
function: a finding.

**Where the function under check can be a value at all.** Nowhere in its own text but as a call's head (fix L1, `A2`;
with no `by` it is not in scope, `A1`; in its own type it is rejected, `A7`, `A7b`; a constructor field of function
type does not exist, D36, `FBox`). So it is compared only as the HEAD of its own closed-off call: the sealed program
`⌈f(σ)⌉` a recursive call at an unknown makes (D135), whose comparison with another sealed call compares the heads
(`convT` → `conv`) and so reaches [Conv-fun] between `f` and the other global. Every such comparison is REJECTED
(`S1`, `S2` with a body like `Gr`'s, `S9` as an argument whose parameter's type names `Gs`, `S10` through a global
that calls `Gs`, `S4c` through two closures): `f`'s generic call closes off again to `⌈f(σ')⌉`, the other's runs to
a value or to a sealed call of an earlier global, whose heads are the same pair again, on the comparison stack
(least relation), or a different earlier global, which recurses on finitely many pairs. Compared with ITSELF the
fast path answers (`S3`, `S8`, `S11`: the same value, no [Conv-fun]): the fact says "different". Two accepted
globals with the same body are not identified when both are stuck (`S7`: true, rejected; incompleteness, CV7).
-/

open Ochr Ochr.Test Ochr.Meaning.Conv

ochr ConvAtkCur uses Nats, Fixtures {
  reject inductive FBox := MkF(h : Π(m : Nat). Nat)
  def G0 (n : Nat) : Nat := Z
  def Gs (n : Nat) : Nat := match n { Z => Z, S k => Z }
  def Gh (n : Nat) : Nat := Gs(n)
  def Gr (n : Nat) : Nat by n := match n { Z => Z, S m => Gr(m) }
  def Gc (n : Nat) : Nat by n := match n { Z => Z, S m => Gc(m) }
  def P9 (k : Nat) (x : Nat) (e : Eq(Nat, x, Gs(k))) : Nat := Z
  reject def A1 (n : Nat) : Nat := (let e : Eq(Π(m : Nat). Nat, A1, G0) = refl; Z)
  reject def A2 (n : Nat) : Nat by n := match n { Z => (let e : Eq(Π(m : Nat). Nat, A2, Gr) = refl; Z), S m => A2(m) }
  reject def A7 (n : Nat) (e : Eq(Π(m : Nat). Nat, A7, G0)) : Nat := Z
  reject def A7b (n : Nat) : Eq(Π(m : Nat). Nat, A7b, G0) := refl
  reject def S1 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, S1(m), Gs(m)) = refl; Z) }
  reject def S2 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, S2(m), Gr(m)) = refl; S2(m)) }
  def S3 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, S3(m), S3(m)) = refl; Z) }
  reject def S4c (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Π(k : Nat). Nat, λ(k : Nat) : Nat => S4c(clone(m)), λ(k : Nat) : Nat => Gs(clone(m))) = refl; Z) }
  reject def S7 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, Gr(m), Gc(m)) = refl; S7(m)) }
  def S8 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, S8(m), S8(clone(m))) = refl; Z) }
  reject def S9 (n : Nat) : Nat by n := match n { Z => Z, S m => P9(clone(m), S9(clone(m)), refl) }
  reject def S10 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Nat, S10(m), Gh(m)) = refl; Z) }
  def S11 (n : Nat) : Nat by n := match n { Z => Z, S m => (let e : Eq(Π(k : Nat). Nat, λ(k : Nat) : Nat => S11(clone(m)), λ(k : Nat) : Nat => S11(clone(m))) = refl; Z) }
}

#guard (run "ConvAtkCur" ConvAtkCur).rejectedWith [
  ("A1", "A1 is not in scope in its own body: it declares no decreasing parameter (`by x`), so it is not recursive (D31)"),
  ("A2", "[Rec] A2 occurs in its own body other than as the head of a call (fix L1)"),
  ("A7", "A7 occurs in its own type"),
  ("S1", "the ascribed term has type ⊤, expected Eq(Nat, ⌈S1(σ1)⌉, ⌈Gs(σ1)⌉)"),
  ("S2", "the ascribed term has type ⊤, expected Eq(Nat, ⌈S2(σ1)⌉, ⌈Gr(σ1)⌉)"),
  ("S7", "the ascribed term has type ⊤, expected Eq(Nat, ⌈Gr(σ1)⌉, ⌈Gc(σ1)⌉)"),
  ("S9", "argument 3 (e) has type ⊤, expected Eq(Nat, ⌈S9(σ1)⌉, ⌈Gs(σ1)⌉)"),
  ("S10", "the ascribed term has type ⊤, expected Eq(Nat, ⌈S10(σ1)⌉, ⌈Gs(σ1)⌉)")]
