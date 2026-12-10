import Ochr.Examples.Equality
open Ochr Ochr.Test
-- lead93: the trace window around EqInjType.J1's checked run of `.val ⌈F(σ0)⌉`
#eval do
  let r := runWith (some Prelude) "EqInjType" EqInjType { recordEvals := true }
  for (row : Row) in r.rows do
    if row.name != "J1" then continue
    let es : Array (Bool × Term × Option Bool × (Option Value × Option Value) × Nat × Nat) := row.trace.filterMap fun e => match e with
      | LogEntry.evalRec x t own hg _ st => some (x, t, own, hg, st.privateDepth, st.depth)
      | _ => none
    let isRoot : Bool × Term × Option Bool × (Option Value × Option Value) × Nat × Nat → Bool := fun e =>
      !e.1 && e.2.2.1 == some true && (match e.2.1 with | Term.val (Value.sealed _) => true | _ => false)
    let idx := es.findIdx? isRoot
    match idx with
    | none => IO.println "no root"
    | some i =>
      for j in [i - (min i 14) : min es.size (i + 3)] do
        let (x, t, own, hg, pd, d) := es[j]!
        IO.println s!"{j} {if x then "exit " else "enter"} {(t.pp []).take 90} own {own} hint {(hg.1.map Value.pp).getD "-"} given {(hg.2.map Value.pp).getD "-"} priv {pd} depth {d}"
