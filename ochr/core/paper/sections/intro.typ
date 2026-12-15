#import "../style.typ": *

Here is an in-place addition on Peano numerals. It walks down the successors of `*x` until it reaches the final `Z` and moves `y` into that spot:

```
AddM(x : &Nat, y : Nat) : Unit by x :=
  match *x { Z => *x := y, S p => AddM(&p, y) }
```

`&Nat` is a mutable borrow in the sense of Rust: a unique, temporary right to read and write a `Nat` owned by someone else. In the successor case the pattern variable `p` names the predecessor field in place, and `&p` reborrows it for the recursive call; `by x` says that the recursion is structural on `x`. Here is a theorem about `AddM`, stated and proved in the same language:

```
AddMZero(x : &Nat) : Id(Unit, AddM(&*x, 0), ()) by x :=
  match *x { Z => refl, S p => AddMZero(&p) }
```

The statement says that running `AddM(&*x, 0)`, which lends the number behind `x` to the call and so leaves `x` usable afterwards, is indistinguishable from doing nothing: both return `()`, and both leave the number behind `x` as it was. The proof is structural recursion and nothing else. There is no pure model of `AddM`, no refinement relation, no loop invariant, no separation-logic assertion and no translation into another language. The checker accepts the recursive call as a proof of the successor case by running both sides of the equation on a symbolic input and comparing what they leave behind.

This paper is about the type theory that makes that possible.

== The two-language problem <sec-intro-two>

Verified software is usually built in one of two ways. In the first, everything is written in a pure proof assistant such as Lean or Coq, and performance comes from the compiler's ability to turn functional updates into in-place ones where it can prove the old value is dead. In the second, the efficient program is written in an imperative language, and a separate pure specification is related to it by a refinement proof: Verus @verus and Creusot @creusot check Rust against specifications discharged by SMT, VeriFast checks C against separation-logic contracts, and Aeneas @aeneas translates safe Rust into a pure Lean program about which the user then proves theorems.

Both routes keep two artifacts. In the second route this is visible: there is a program and there is a specification, and the proof is about their relationship. In the first route it is hidden but present: the program the proof is about is not the program that runs, and the gap is bridged by an optimisation the programmer cannot state or rely on.

Aeneas comes closest to closing the gap. Its insight is that Rust's ownership discipline makes mutation equivalent to state passing: a function taking `x : &mut T` is a pure function returning, besides its result, a _backward function_ that computes the final value of `*x`. Aeneas performs this translation once, eagerly, for a whole program, and the user proves theorems about the translated Lean code, where the backward functions appear as ordinary definitions. The user therefore works in two languages at once, and must understand how one maps onto the other.

We show that this translation can be performed *inside the type checker, lazily, as definitional equality, and in the source language itself*.

Two lines of work already use one language. Low\* @lowstar writes low-level code in F\* against an explicit memory model and reasons about it with pre- and postconditions, and Cogent @cogent gives in-place code a purely functional semantics through linear types and generates that semantics for proofs. The claim behind Ochr is stronger: in one system where the in-place algorithm itself appears in types and is unfolded by conversion, a development needs no model and no agreement proof, and so, even without automation, is of comparable size to the three pieces of the usual approach, a specification, an implementation and a proof that they agree (@sec-eval-hashmap). This paper presents the calculus that makes such developments possible, and the evidence that it is sound.

== Three ideas

*Observational equality.* The type $ty("Id")(A, t, u)$ compares two computations $t$ and $u$ of result type $A$, run from the current state. It holds when they return equal values and leave equal contents in every place they may write. `Id` is a derived proposition, with no introduction or elimination rules of its own: at a given environment it computes to a conjunction of ordinary equations between two _observations_, the tuples of result and final contents, and these compute further by the structure of the data, in the manner of observational type theory @ott. The places a computation may write are read off its syntax, so they are an output of the computation like its result. This is the sense in which Ochr has no pure/impure divide: any program may appear in a type, and what it does to its environment is part of what the type talks about.

*Closing off.* Definitional equality in Ochr is normalisation by a deterministic symbolic machine. On symbolic inputs the machine gets stuck, and a stuck effectful call, unlike Lean's stuck `Nat.add n 0`, cannot name itself, because part of what it produces lives in the places it borrowed. We _close off_ such a call: its result and the final content of each borrowed place become _sealed programs_, closed source programs such as #seal(`let c = σ; AddM(&c, 0); c`), the pure wrapper a programmer would write anyway, which run again when a case split refines `σ`. They play the role of Aeneas's backward functions for one call (@sec-eval).

*Induction hypotheses at the call site.* When the checker types a recursive call such as `AddMZero(&p)`, it evaluates the callee's statement at the call site on the callee's frame alone, where it means what it means in the callee's own check, and the goal, computed through the caller's data, successor included, reduces to it (@sec-overview). Evaluation thus performs the frame argument that a proof about a translated program makes by hand, and soundness rests on the frame property that ownership provides: a call can affect only what it is passed.

== The central difficulty: two paths must agree <sec-intro-why>

Pédrot and Tabareau's fire triangle @fire-triangle shows that a type theory with substitution of arbitrary terms, dependent elimination and observable effects is inconsistent. Their observable effects concern closed terms, and ownership rules them out: a closed Ochr program can mutate only places it created itself, so it behaves like the value it computes. For open terms Ochr keeps dependent elimination and lets only values into types, sealed programs among them, as in their call-by-value analysis (@sec-related). The price is that a statement is evaluated along two paths, once at a definition's most general call, where stuck calls close off, and again directly at each instance, and any decision the two paths take differently can prove `False`. The rules that keep them in agreement follow one principle, that no decision which changes a result is read from a normal form (@sec-typing-two). Finding them has been the main difficulty of the design: each was forced by a counterexample, a closed proof of `False` or an accepted program that goes wrong.

== Contributions

- A core calculus, Ochr, combining mutable borrows with a dependent type theory with inductive definitions and a universe of proof-irrelevant propositions, whose logical connectives are themselves inductive definitions and whose definitional equality unfolds imperative code (@sec-calculus, @sec-eval).
- _Closing off_, which gives every stuck effectful call a neutral form made of sealed source programs, including calls that return borrows (@sec-eval).
- An observational equality between computations, a derived proposition that computes to ordinary equations (@sec-obs).
- The principle that keeps the two evaluation paths of a type theory whose conversion is an effectful evaluator in agreement, and the side conditions it yields, each with the counterexample that forced it (@sec-typing).
- The properties Ochr is designed to have, with their evidence (@sec-meta): soundness of a first-order typed fragment, proved on paper conditional on naturality and on invariants of the machine, both stated as assumptions; consistency and the agreement of the two paths are conjectures, with a set-theoretic model sketched and a differential fuzzer; nothing is mechanised, and termination of type checking is open.
- An executable checker in Lean 4 that checks every example in the paper, with a regression test for every false proof found while designing the calculus, most beside an accepted near-miss; and two case studies, a hash map compared with Aeneas's development and an in-place quicksort (@sec-impl).

== Scope <sec-intro-scope>

Ochr is a core calculus, and it covers a small part of Rust (@fig-scope). Its borrow checking is also not modular in the way Rust's is. Checking is by running, so whether a caller checks can depend on its callee's body and on which of its inputs are concrete, though never through which borrows end: a callee that returns a borrow keeps every borrowed argument borrowed until that borrow ends, whether it runs or gets stuck. A call to an opaque definition, or to a function parameter, is stuck at once and behaves according to its signature alone. Conversion likewise unfolds callees, so extracting a helper function can change which equations hold by `refl` (@sec-typing).

#figure(kind: image, supplement: [Figure], placement: auto,
  block(breakable: false, { set text(size: 8.5pt); set par(justify: false); table(columns: (30%, 70%), stroke: none, inset: (x: 4pt, y: 2.5pt), align: (left, left),
    table.hline(stroke: 0.5pt),
    [*Rust feature*], [*In Ochr*],
    table.hline(stroke: 0.4pt),
    [`&mut`, reborrowing], [Yes, with exclusivity enforced by running the program (@sec-eval).],
    [Returned borrows], [Yes, with one region per call: a call that returns a borrow into its first argument keeps its second borrowed too, run or stuck, where Rust would accept a lifetime on the first alone.],
    [Shared borrows `&T`], [No.],
    [Loops], [No; structural recursion only.],
    [Borrows in data], [No: no `Option<&mut T>`, `iter_mut` or `split_at_mut`, and no pair of borrows as a result.],
    [Two-phase borrows], [No: an argument that reads a place an earlier argument borrows needs a temporary.],
    [Generic $\&A$], [Yes, for $A : ty("Type")_0$, function types included, so a generic `swap` checks (@sec-calculus).],
    [`'static` borrows], [No: a returned borrow derives from a borrow argument (@sec-discussion).],
    [Moves, `Copy`, `clone`], [Yes: runtime reads of non-copy data move, `clone` copies, and closures follow `Fn` (@sec-eval).],
    [Integers, arrays], [Peano numbers only; arrays as a library, borrowed in parts only through a continuation, and growable vectors as a user type with a dependent field (@sec-eval-qs).],
    [`unsafe`, interior mutability], [No.],
    table.hline(stroke: 0.5pt),
  )}),
  caption: [The part of Rust that Ochr covers.],
) <fig-scope>
