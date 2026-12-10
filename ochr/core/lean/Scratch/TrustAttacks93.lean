import Ochr.Examples.DependentFields
open Ochr Ochr.Test
/-! lead93 (RULING-93-1 (2)): attacks on the TRUST of a checked embedded value. A checked run of `.val ⋆` asks only that
its hint is a proposition; a sealed program's type is recomputed by a CHECKED re-run of its text with the captured
values embedded (`sealedType?`). Each program tries to bring a proof token made at one proposition to a checked
embedded position whose hint is another, to get an accepted definition of an empty type. -/
ochr TrustAttacks93 uses DepFields {
  -- a function whose body is stuck on its number, holding a proof argument: `G(σ, ⋆)` closes off
  def G (n : Word) (h : IsSucc(n)) : IsSucc(n) := match n { Zero => match h {}, Succ(m) => refl, }
  -- T1: the stuck call's sealed program, refined in an arm the proof's proposition excludes: its re-run checks `⋆`
  -- at `IsSucc(Zero)` (False). The arm is dead (h : IsSucc(Zero) there too): accepted, and no closed False follows
  def T1 (n : Word) (h : IsSucc(n)) : IsSucc(n) := (let r = G(n, h); match n { Zero => r, Succ(m) => r, })
  def T1Run : IsSucc(Succ(Zero)) := T1(Succ(Zero), refl)
  reject def T1Bad : IsSucc(Zero) := T1(Zero, refl)
  -- T2: the stuck call's result, kept, then the number it was stuck on overwritten: the sealed program holds the
  -- number's OLD value, so its re-run's hint is still the old proposition
  reject def T2 (n0 : Word) (h : IsSucc(n0)) : IsSucc(Zero) := (let n = n0; let r = G(n, h); n := Zero; r)
  def T2Ok (n0 : Word) (h : IsSucc(n0)) : IsSucc(n0) := (let n = n0; let r = G(n, h); n := Zero; r)
  -- T3: a proof field of a matched value passed to a stuck call, then the field its type mentions rewritten
  reject def T3 (p : &Pos) : IsSucc(Zero) := (
    match *p { MkPos(n, h) => (let r = G(n, clone(h)); n := Zero; r), })
  -- T4: a closure capturing a proof, stuck inside, applied after the captured number's place is rewritten
  reject def T4 (n0 : Word) (h : IsSucc(n0)) : IsSucc(Zero) := (
    let n = n0; let c = (λ(u : Unit) : IsSucc(n0) => G(n0, clone(h))); n := Zero; c(()))
  -- T5: a witness of a proposition with a proof field, its number generalised by a match on it
  def T5 (e : ExSucc) : ⊤ := match e { WitS(w, h) => (let r = G(w, h); match w { Zero => match r {}, Succ(m) => refl, }), }
  reject def T5Bad (e : ExSucc) : False := match e { WitS(w, h) => (let r = G(w, h); match w { Zero => match r {}, Succ(m) => match r {}, }), }
  -- T6: a stuck call of FUNCTION type holding a proof argument, then called: the call types its head by `sealedType?`,
  -- a CHECKED re-run of `H(σ, ⋆)` with `⋆` embedded at `IsSucc(σ)`; in the arm `Zero` the re-run is `H(Zero, ⋆)`, `⋆`
  -- at `IsSucc(Zero)` (False), accepted: the arm is dead (h : IsSucc(Zero) there)
  def H (n : Word) (h : IsSucc(n)) : (Π(u : Unit). IsSucc(n)) := match n { Zero => match h {}, Succ(m) => (λ(u : Unit) : IsSucc(n) => refl), }
  def T6 (n : Word) (h : IsSucc(n)) : IsSucc(n) := (let f = H(n, h); f(()))
  def T6Dead (n : Word) (h : IsSucc(n)) : IsSucc(n) := (let f = H(n, h); match n { Zero => f(()), Succ(m) => f(()), })
  def T6Run : IsSucc(Succ(Zero)) := T6Dead(Succ(Zero), refl)
  reject def T6Bad (n : Word) (h : IsSucc(n)) : False := (let f = H(n, h); match n { Zero => f(()), Succ(m) => f(()), })
  -- T7: the stuck function kept, the number's place rewritten before the call (the sealed program holds the old value)
  reject def T7 (n0 : Word) (h : IsSucc(n0)) : IsSucc(Zero) := (let n = n0; let f = H(n, h); n := Zero; f(()))
  reject def Ctl : False := ()
}

#eval IO.println (run "TrustAttacks93" TrustAttacks93).show

-- Coverage: each declaration's checked runs of `.val w` at a trusted kind, with the hint of each `⋆`
#eval do
  let r := runWith (some Prelude) "TrustAttacks93" TrustAttacks93 { recordEvals := true }
  for (row : Row) in r.rows do
    let xs : Array String := row.trace.foldl (fun acc e => match e with
      | LogEntry.evalRec false (.val w) (some true) hg _ _ => match w with
        | .proof => acc.push s!"⋆ at {(hg.1.map Value.pp).getD "no hint"}"
        | .ind .. => acc.push s!"ctor {w.pp}" | .clo .. => acc.push "closure" | .sealed _ => acc.push s!"sealed {w.pp}"
        | _ => acc
      | _ => acc) #[]
    IO.println s!"{row.name}: {xs.size} checked trusted .val runs: {xs.toList.eraseDups.take 5}"
