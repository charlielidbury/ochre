import Ochr.Examples.Registry

/-! # `lake exe selfcheck`: the self-checking mode against production (D185)

The regression that keeps production and the self-checking mode (`Config.selfCheck`, `Ochr/SelfCheck.lean`) from
drifting apart. The consistency theorem is about a program accepted in the self-checking mode, and production is the
same code with its tests off, so the two must give the same verdict on every program of the suite and the case
studies. Each block is checked in both modes; the self-checking mode's rows are printed (verdict, message, location,
log count), and every row that differs from production's is printed with `DIFF`, and with `FINDING` if production
accepted it and the self-checking mode refused it with a `[self-check]` error (the checker broke its own invariant on
an accepted program: report it). Exits non-zero if any row differs. Arguments: block names to check only those, or
`-name` to leave one out. About half an hour on the whole suite, most of it `Quicksort`; not a default target. -/

open Ochr Ochr.Test Ochr.Registry

def rowsOf (r : Report) (n : String) : List String :=
  r.rows.map fun row =>
    let v := match row.verdict with
      | .accepted => "accepted"
      | .rejected m l => s!"rejected: {m} @ {repr l}"
      | .undecided m => "undecided: " ++ m
    s!"{n}.{row.name}: {v} [log {row.trace.size}]"

def main (args : List String) : IO UInt32 := do
  let only := args.filter (!·.startsWith "-")
  let skip := (args.filter (·.startsWith "-")).map (·.drop 1 |>.toString)
  let mut diffs := 0
  let mut findings := 0
  let mut rows := 0
  for (n, p) in programs ++ caseStudies do
    if !only.isEmpty && !only.contains n then continue
    if skip.contains n then continue
    let t0 ← IO.monoMsNow
    let off := rowsOf (runWith (some Prelude) n p {} 2000000 (located := false)) n
    let t1 ← IO.monoMsNow
    let on := rowsOf (runWith (some Prelude) n p { selfCheck := true } 2000000 (located := false)) n
    let t2 ← IO.monoMsNow
    for r in on do IO.println r
    rows := rows + on.length
    if on != off then
      for (a, b) in off.zip on do
        if a != b then
          diffs := diffs + 1
          let finding := a.endsWith "]" && (a.splitOn ": accepted [").length > 1 && (b.splitOn "INTERNAL [self-check]").length > 1
          if finding then findings := findings + 1
          IO.println s!"{if finding then "FINDING" else "DIFF"} production: {a}\n  self-checking: {b}"
      if on.length != off.length then
        diffs := diffs + 1
        IO.println s!"DIFF {n}: {off.length} rows in production, {on.length} self-checking"
    IO.eprintln s!"#time {n} production {t1 - t0} ms, self-checking {t2 - t1} ms"
    (← IO.getStdout).flush
  IO.println s!"selfcheck: {rows} rows, {diffs} differ from production, {findings} findings"
  return if diffs == 0 then 0 else 1
