import Ochr.Examples.Registry

/-! TRIAL (`arch1`, certifying mode): the suite and the case studies checked in production mode (`certify := 0`)
and in certifying mode (`certify := 4`; 1 to 3 its parts), the verdicts of both and the check time of each block. Dev tooling. -/

open Ochr Ochr.Test Ochr.Registry

def main (args : List String) : IO UInt32 := do
  let lvl := (args.head? >>= String.toNat?).getD 0
  let mode := toString lvl
  let only := args.drop 1
  let cfg : Config := { certify := lvl }
  let mut total := 0
  for (name, p) in programs ++ caseStudies do
    if !only.isEmpty && !only.contains name then continue
    let t0 ← IO.monoMsNow
    let r := run name p cfg
    let sh := r.show
    IO.println sh
    let t1 ← IO.monoMsNow
    total := total + (t1 - t0)
    IO.println s!"#time {name} {t1 - t0}"
  IO.println s!"#total {mode} {total}"
  return 0
