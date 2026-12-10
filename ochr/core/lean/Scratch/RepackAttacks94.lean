import Ochr.Examples.DependentFields
open Ochr Ochr.Test
/-! lead94 (RULING-94-1 (2)): attacks on `RepackC`, the checker half of [Repack]'s soundness. The model's typed read
asks the content to be a CLOSED member of its type; the checker's typed read tests it with [Repack] "read whole" (in
the type part, before the access). Each program rewrites the index `n` of `V := MkV(n : Word, x : Fin1(n))` (a tree
field: `Fin1(Zero)` is `Void`, `Fin1(Succ(_))` is `One`) to `Zero` while `x` holds `O`, then reads the open record whole
in some way, and tries to reach `x` at `Fin1(Zero)` = `Void` (an accepted closed `False`). An ACCEPTED program that reads
an open record whole is a fault of the checker. -/
ochr RepackAttacks94 uses DepFields {
  inductive P := MkP(a : V, b : Word)
  -- R1: an owned record, its index rewritten, then moved whole
  reject def R1 : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; let w = v; match w { MkV(m, y) => match y {}, }), })
  -- R2: copied whole by `clone`
  reject def R2 : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- R3: passed whole to a call
  def Get (w : V) : Fin1(VN(w)) := match w { MkV(m, y) => y, }
  reject def R3 : Void := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; Get(v)), })
  -- R4: returned whole while open
  reject def R4 : V := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; v), })
  -- R5: read whole through a borrow
  reject def R5 : False := (let v = MkV(Succ(Zero), O); let r = &v; match *r { MkV(n, x) => (n := Zero; let w = clone(*r); match w { MkV(m, y) => match y {}, }), })
  -- R6: with the field lent while the index is rewritten, then read whole (the lent part an unknown for [Repack])
  reject def R6 : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (let b = &x; n := Zero; let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- R6b: the same, the borrow used after the read
  reject def R6b : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (let b = &x; n := Zero; let w = clone(v); let u = clone(*b); match w { MkV(m, y) => match y {}, }), })
  -- R7: nested: the open record inside a pair read whole
  reject def R7 : False := (let p = MkP(MkV(Succ(Zero), O), Zero); match p { MkP(a, c) => match a { MkV(n, x) => (n := Zero; let q = clone(p); match q { MkP(a2, c2) => match a2 { MkV(m, y) => match y {}, }, }), }, })
  -- R8: captured whole by a closure while open, the closure called
  reject def R8 : Void := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; let c = (λ(u : Unit) : Void => Get(clone(v))); c(())), })
  -- R9: the index rewritten under a match on an unknown (a stuck block), the record read whole after it
  reject def R9 (k : Word) : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (match k { Zero => n := Zero, Succ(j) => (), }; let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- R10: as an `Id` side
  reject def R10 : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; let e = Id(V, clone(v), clone(v)); let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- R11: the INDEX lent, rewritten through its borrow, the record read whole while the borrow is live (the index an
  -- unknown for [Repack]; the access then ends the borrow and the reference reads `MkV(Zero, O)`)
  reject def R11 : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (let b = &n; *b := Zero; let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- R11b: the same, the borrow used after the read so that it is live at the read
  reject def R11b : False := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (let b = &n; *b := Zero; let w = clone(v); let z = clone(*b); match w { MkV(m, y) => match y {}, }), })
  -- R12: the whole record lent, the index rewritten through the borrow's field, the record read through a second path
  reject def R12 : False := (let v = MkV(Succ(Zero), O); let r = &v; match *r { MkV(n, x) => (n := Zero; let w = clone(v); match w { MkV(m, y) => match y {}, }), })
  -- controls: refilled before the read (accepted), and the twin with the index restored
  def C1 : Word := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; n := Succ(Zero); VN(clone(v))), })
  def C2 : Word := (let v = MkV(Succ(Zero), O); match v { MkV(n, x) => (n := Zero; let m = Succ(Zero); n := m; VN(v)), })
  reject def Ctl : False := ()
}

#eval IO.println (run "RepackAttacks94" RepackAttacks94).show
