import Ochr.Test
import Ochr.Meaning.Steps.ErasedWrap
import Ochr.Meaning.Steps.LemmaCallRef
import Ochr.Meaning.Steps.LemmaCallElim

/-!
# The step for the CALL OF A LEMMA: stated, tested at `U` and `V`, derived (lead62, 2026-12-01; docs/31 D354, D355)

The erased wrapper (`ErasedProofAt`, D322) at `g(ā)` where the table reads the call as a proof. The reference's run is
the token at `prop True` at the state it started from, exactly when its arguments' runs succeed (`runT_lemmaCall`,
D353). So the step's content is (R3): **the type the checker gives the call means a TRUE proposition**, which comes from
the head's membership (`GlobalsOk.mem`: `•` in `prop (piProp …)`), the ELIMINATION at the arguments' meanings
(`piTyAt0_elim_mem`, D351/D352: `piProp` is "at every member of each domain"), each argument a member of its domain,
and the checker's codomain at the arguments meaning the model's codomain at their meanings ([Call-type]).

**What the attack showed, stated in the facts.**
(i) EVERY ARGUMENT BUT A BORROW RUNS ON A PRIVATE COPY whose writes do not survive, and the whole call runs on a copy
too: the checker's `stmtArgIf` (`Decide.stmtArgInPlace`: in place exactly when the argument's declared type is a borrow)
inside `evalAt`'s `inStatement` (`env := before`); the reference's `runArgs` (`SM.stmtIf (stmt && !(declOf a matches
.ref _))`) inside `SM.erasedIf`, which returns the call's ENTRY state. The same decision (`K.D.declOf`, the checker's own
`declOf` under `withLive`, `DecisionsInst`) makes both choices, so both sides see a borrow argument's in-place write in
the LATER arguments of the same call, and neither sees an earlier statement argument's write; after the call both have
dropped every write (block `LCStep`: `W4`, `W4b`, `W4d`, `W4e`, `W5`, `W5b`, pinned). `LemmaCallRunG` concludes the
reference's `runArgs` from the call's ENTRY state, at the call's own flags.
(ii) AN ARGUMENT'S RETURNED TYPE MAY NAME UNKNOWNS MADE INSIDE ITS COPY, and so may the call's type: `V6`
(`Pz(match x { MkP(a, b) => a })`, accepted) returns `Or2(Eq(Nat, σ1, 0), ⊤)`, with `σ1` made by the in-place
refinement of `x` inside the argument's copy (pinned: the unknowns grow from 1 to 3, one η record, the environment and
the goal restored). What links them to the restored state is the η record `σ0 := MkP(σ1, σ2)`, which `restoreKeep` keeps
(with the unknowns' types): the call point's assignment `ρc` extends `ρ` over the copy's unknowns (`Ext` from the
entry), and the restored state's assignment `ρ'` agrees with it wherever the call's type reads (`LemmaRestoreG`), so
the η record holds at `ρ'` as at `ρc` (`Pre`'s `Asg`).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr LCStep {
  inductive Pr := MkP(a : Nat, b : Nat)
  def Fst (x : Pr) : Nat := match x { MkP(a, b) => a, }
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  def L (n : Nat) : Eq(Nat, n, n) := refl
  def U (n : Nat) : Eq(Nat, n, n) := L(n)
  def Sy (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, b, a) := symm(h)
  def V (n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, Z, n) := Sy(n, Z, h)
  def Pz (a : Nat) : Or2(Eq(Nat, a, Z), Eq(Nat, Z, Z)) := inr(refl)
  def V6 (x : Pr) : Nat := (Pz(match x { MkP(a, b) => a, }); Z)
  reject def V7 (x : Pr) : Or2(Eq(Nat, Fst(x), Z), Eq(Nat, Z, Z)) := Pz(match x { MkP(a, b) => a, })
  def LB2 (y : &Nat) (x : &Nat) (h : Eq(Nat, *x, S(Z))) : Eq(Nat, *x, S(Z)) := h
  def LB3 (u : Unit) (x : &Nat) (h : Eq(Nat, *x, Z)) : Eq(Nat, *x, Z) := h
  def W4 (n : Nat) (m : Nat) : Eq(Nat, S(Z), S(Z)) := LB2((n := S(Z); &m), &n, refl)
  reject def W4b (n : Nat) (m : Nat) (h : Eq(Nat, n, S(Z))) : Eq(Nat, n, S(Z)) := LB2((n := Z; &m), &n, h)
  def W4d (n : Nat) (m : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := (LB2((n := S(Z); &m), &n, refl); (h : Eq(Nat, n, Z)))
  reject def W4e (n : Nat) (m : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := (LB2((n := S(Z); &m), &n, refl); (refl : Eq(Nat, n, S(Z))); h)
  def W5 (n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := LB3((n := S(Z)), &n, h)
  reject def W5b (n : Nat) : Eq(Nat, S(Z), Z) := LB3((n := S(Z)), &n, refl)
  def F (x : Nat) : Nat := (let q = Sy(x, x, refl); x)
  def G (m : Nat) : Nat := F(S(m))
}

namespace Ochr.Meaning.Steps.LemmaCallStep

open Ochr

/-- Each program's verdict, with the rejection's message. -/
def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "LCStep" LCStep {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

-- (i) the writing argument. `W4`: an EARLIER BORROW argument `(n := S(Z); &m)` runs in place and writes `n`; the later
-- borrow argument `&n` reads `1` (the call's type `Eq(Nat, 1, 1)`); `W4b`: the same write seen (`*x` is `0`, so `h`'s
-- `Eq(σ0, 1)` is compared with `False`); `W4d`/`W4e`: after the call `n` is `σ0` again (the call is erased: its writes
-- dropped). `W5`/`W5b`: an earlier STATEMENT argument's write `(n := S(Z))` is on its copy: `&n` reads `σ0`. (ii) `V7`:
-- the TRUE claim at the copy's unknown rejected (completeness, as `LCAtk`'s `U3`).
#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("V7", "the body of V7 has type Or2(Eq(Nat, σ1, 0), ⊤), but the goal is Or2(Eq(Nat, ⌈Fst(σ0)⌉, 0), ⊤)"),
  ("W4b", "argument 3 (h) has type Eq(Nat, σ0, 1), expected False"),
  ("W4e", "the ascribed term has type ⊤, expected Eq(Nat, σ0, 1)"),
  ("W5b", "argument 3 (h) has type ⊤, expected Eq(Nat, σ0, 0)")]

#guard verdicts.length == 20

/-- The log of a definition's check, every located term's state on entry and exit. -/
def logOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "LCStep" LCStep { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- What a state's environment holds, comparably. -/
def envKey (e : Env) : List (List (Value × Option Value) × List Value) :=
  e.toList.map fun fr => (fr.binds.toList.map fun b => (b.val, b.ty), fr.temps.toList)

/-- The state on entry to the evaluation whose exit is the `i`-th entry of the log, at location `l`. -/
def entryBefore (es : List LogEntry) (i : Nat) (l : Loc) : Option MState :=
  ((es.take i).reverse.find? fun e => match e with
    | .state l' false _ _ => l' == l
    | _ => false).bind fun e => match e with
    | .state _ _ _ st => some st
    | _ => none

/-- Every exit returning `⋆`: the type returned, whether the environment, the goal and the borrow counter are the
entry's, the unknowns' count before and after, the η records after. -/
def proofExits (nm : String) : List (String × Bool × Nat × Nat × Nat) :=
  let es := logOf nm
  es.zipIdx.filterMap fun (e, i) => match e with
    | .state l true (some (.proof, T)) st =>
      (entryBefore es i l).map fun st₀ => ((T.map Value.pp).getD "-",
        envKey st₀.env == envKey st.env && st₀.goal == st.goal && st₀.nextLoan == st.nextLoan,
        st₀.absTy.size, st.absTy.size, st.etaRefs.length)
    | _ => none

-- `U`'s call `L(n)`: `⋆` at `⊤` (the codomain `Eq(Nat, σ0, σ0)`, normalised), the environment, goal and counters the
-- entry's, no unknown made. `V`: the read of `h` (`Eq(Nat, σ0, 0)`) and the call `Sy(n, Z, h)` at `Eq(Nat, 0, σ0)`, the
-- codomain `Eq(Nat, b, a)` at the arguments' values. `V6`: the call's type names `σ1`, made in the argument's copy; the
-- unknowns grow from 1 to 3 and one η record is kept, the environment and goal restored.
#guard proofExits "U" == [("⊤", true, 1, 1, 0)]
#guard proofExits "V" == [("Eq(Nat, σ0, 0)", true, 1, 1, 0), ("Eq(Nat, 0, σ0)", true, 1, 1, 0)]
#guard proofExits "V6" == [("Or2(Eq(Nat, σ1, 0), ⊤)", true, 1, 3, 1)]

/-- The deep log (call depth above 0, private copies included). -/
def deepOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "LCStep" LCStep { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

-- the UNTYPED run with the type wanted: `G` runs `F`'s body in place, untyped; `let q = Sy(x, x, refl)` wants a type
-- (D158), and the checker returns one (`declCallType`, no argument checked): `⊤` here
#guard ((deepOf "G").filterMap fun e => match e with
    | .deep true (some (.proof, T)) _ => some (T.map Value.pp)
    | _ => none) == [some "Π(a : Nat) (b : Nat) (h : Eq(Nat, a, b)). Eq(Nat, b, a)", none, some "⊤"]

-- `LemmaCallRunG`'s clause on the deferred record (lead65, docs/31 D358): at every exit returning `⋆` (each erased call's
-- among them) the record of a deferred call type is clear, at `U`, `V`, `V6` (the located log) and at `G`'s body run in
-- place (the deep log: the head, the argument `refl`, the call `Sy(x, x, refl)` that the `let` does not defer)
#guard ["U", "V", "V6"].all fun nm => (logOf nm).all fun e => match e with
  | .state _ true (some (.proof, _)) st => st.callTyLater.isNone
  | _ => true
#guard ["U", "V", "V6"].all fun nm => ((logOf nm).filter fun e => e matches .state _ true (some (.proof, _)) _).length > 0
#guard ((deepOf "G").filter fun e => match e with
  | .deep true (some (.proof, _)) st => st.callTyLater.isNone
  | _ => false).length == 3
#guard ((deepOf "G").filter fun e => e matches .deep true (some (.proof, _)) _).length == 3

end Ochr.Meaning.Steps.LemmaCallStep

/-! ## The step, and the facts it is derived from -/

namespace Ochr.Meaning.Steps.Form.LemmaCall

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Form.Erased Ochr.Meaning.Steps.LemmaCallElim

/-- **The step for the call of a lemma** (D320's row "call of a lemma"; RULING-62-T3): the erased wrapper at `g(ā)`, the
head a global other than the definition being checked (a recursive lemma's call of itself is the stage's, `memBelow`:
not covered here). Unfolded at a state where the table reads the call as a proof: the reference's run is `•` at
`prop True` at the SAME state (R1), the checker's value `⋆` (R2), **its type means the TRUE proposition** (R3), `Pre`
and `Rel` across the restore at that state, the goal's meaning kept, `Kept` (R5). -/
def LemmaCallStepG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool),
    K.cur.map (·.1) ≠ some g → ErasedProofAt { K with Δ := Δ } ρ φ n (.call (.const g) as hd)

/-- **(F1) The erased call's run, to its call point and back** (MIXED: the checker's inversion of `evalAt`'s erased path
at a call, `evalCall`'s loop and `callFn`'s proof branch; the arguments' simulation by the induction hypothesis; `Pre`
and `Rel` across the restore). From the step's entry conditions, a successful run of `g(ā)` read as a proof:
* returns `⋆`, keeps what `Kept` asks and the goal;
* reaches a CALL POINT `stc` inside the private copy (the head and the arguments as temporaries), related (`CallPt`)
  to the reference's `runArgs` FROM THE CALL'S ENTRY STATE `s` at the call's own flags (point (i): every argument but a
  borrow on a private copy, the same decision on both sides), under an assignment `ρc` extending `ρ` over the unknowns
  the arguments' copies made (point (ii));
* its type, if any, is [Call-type]'s at the call point (`callType`, typed) or the declared codomain at the arguments
  (`declCallType`, untyped with the type wanted, D158), from the head's stored type `fT`;
* after the restore (`restoreKeep`, `env := before`) the state with `⋆` in flight meets `Pre` and is related to the SAME
  reference state `s` under an extension `ρ'` that reads the call's type as `ρc` does (the copy's unknowns and their η
  records kept: point (ii)'s link), and the run leaves NO deferred call type (`callTyLater` clear: `evalAt` clears the
  record at the start, Machine.lean:2544, and the erased path runs on a private copy, `inStatement`, whose `restoreKeep`
  puts back the saved state's record; a `let` never defers an erased call, 2716-2728);
* (lead90, docs/31 D433) every temporary of the entry is at the exit as it was: the erased path runs on a private copy
  (`inStatement`'s `onCopy`), whose `restoreKeep` puts back the saved Ω (`env := saved.env`). A CHECKER conjunct, from
  which the step's clause on the waiting temporaries is PROVED (stability, `TempsMean.of_pre`). Row LC01.
RESTATED (lead65, docs/31 D358): the last clause was `LaterOk … (prop True)`, "a deferred lemma call's codomain means the
TRUE proposition", truth asserted at an unchecked run (the only runs that defer). It holds vacuously by the clause now
stated, which is about the checker's record alone (`laterOk_of_clear`). -/
def LemmaCallRunG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool)
    (st st' : MState) (typed : Bool) (hint given : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    (K.D.flags (scopeOf s) (.call (.const g) as hd)).2 = true → ModeR st → (typed = true → st.tailNext = false) →
    0 < st.env.size → Pre { K with Δ := Δ } ρ st → RecTie { K with Δ := Δ } ρ st →
    Rel { K with Δ := Δ } ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.call (.const g) as hd).valsOk (Strict.ValsE { K with Δ := Δ } ρ φ) →
    (Term.call (.const g) as hd).absBelow st.absTy.size → (Term.call (.const g) as hd).EmbTyped { K with Δ := Δ } ρ st →
    (Term.call (.const g) as hd).CurHeadOnly { K with Δ := Δ } →
    HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.call (.const g) as hd) hint → (Term.call (.const g) as hd).hasHolePrim = false →
    DecTab K.D st' → OptTyClean st.absTy.size given →
    Runs (Ochr.eval n typed (.call (.const g) as hd) hint given) st bh (v, T?) st' →
    v = .proof ∧ Kept st st' ∧ st'.goal = st.goal ∧
    -- lead90: the private copy's restore puts every temporary back (`onCopy`'s `restoreKeep`: `env := saved.env`)
    (∀ f i w, tempAtM st f i = some w → tempAtM st' f i = some w) ∧
    ∃ (ρc : Assignment) (Δc : Nat → TyS) (πc : Nat → Nat) (stc : MState) (ws : Array Value)
      (tys : Array (Option Value)) (asR : List Res) (sc : SState) (fT : Value) (ρ' : Assignment) (Δ' : Nat → TyS),
      Ext { K with Δ := Δ } ρ π st stc ρc Δc πc ∧
      runArgs { K with Δ := Δ } ρ φ (K.D.flags (scopeOf s) (.call (.const g) as hd)).1 (K.C.global g).2.m [] as s =
        some (asR, sc) ∧
      CallPt { K with Δ := Δc } ρc φ πc stc sc g ws tys (K.C.global g) asR ∧
      (stc.globals.find? (·.name == g)).map (·.ty) = some fT ∧
      (∀ T, T? = some T → ∃ (m bh' : Nat) (st₂ : MState),
        (typed = true ∧ Runs (Ochr.callType m fT ws tys) stc bh' T st₂) ∨
        (typed = false ∧ Runs (Ochr.declCallType m fT ws) stc bh' T st₂)) ∧
      Ext { K with Δ := Δ } ρ π st st' ρ' Δ' π ∧
      (∀ T, T? = some T → ∀ R, StrAgree { K with Δ := Δc } ρc T R → StrAgree { K with Δ := Δ' } ρ' T R) ∧
      Pre { K with Δ := Δ' } ρ' (st'.withTempT .proof T?) ∧
      Rel { K with Δ := Δ' } ρ' φ π (st'.withTempT .proof T?) s ∧
      st'.callTyLater = none ∧
      hintM { K with Δ := Δ' } ρ' st'.goal = hintM { K with Δ := Δ } ρ st.goal

/-- **(F2) The head of a call read as a proof is an accepted lemma** (MIXED: the checker's global table, the table's
reading of the call, the model's reading of the stored Π-type at sort `0`): `g` is among the state's globals, and its
meaning's type is a Π into a proposition with a data codomain (`piTyAt` at `0`). -/
def LemmaHeadG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (st : MState) (s : SState) (g : String) (as : List Term)
    (hd : Bool),
    Pre { K with Δ := Δ } ρ st → Rel { K with Δ := Δ } ρ φ π st s →
    (K.D.flags (scopeOf s) (.call (.const g) as hd)).2 = true →
    ∃ (gd : GDef) (ds : List PiDom) (out : PiCod), st.norm.globals.find? (·.name == g) = some gd ∧
      (K.C.global g).2.m = piTyAt K.dm.read 0 ds out ∧ out.isRef = false

/-- **(F3) [Call-type] at a lemma, TYPED** (MIXED): at related call points, where `callType` (each argument's type
compared with its parameter's by `expectTy`, the codomain evaluated with each parameter bound to its argument's VALUE)
returns `T`, each argument's meaning is a member of its domain at the earlier ones (the argument's own type agreement,
`CallPt.ty`, its goodness, and N3 at `expectTy`), and `T` means the model's codomain at the arguments' meanings. -/
def LemmaCallTypeG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρc : Assignment) (πc : Nat → Nat) (stc st₂ : MState) (sc : SState) (g : String)
    (ws : Array Value) (tys : Array (Option Value)) (asR : List Res) (fT T : Value) (m bh : Nat) (ds : List PiDom)
    (out : PiCod),
    CallPt { K with Δ := Δ } ρc φ πc stc sc g ws tys (K.C.global g) asR →
    (stc.globals.find? (·.name == g)).map (·.ty) = some fT →
    (K.C.global g).2.m = piTyAt K.dm.read 0 ds out →
    Runs (Ochr.callType m fT ws tys) stc bh T st₂ →
    DomMembers K.dm.read ds (asR.map (·.1)) ∧ StrAgree { K with Δ := Δ } ρc T (.plain (out.cod (asR.map (·.1))))

/- (F3u) `LemmaDeclTypeG`, "[Call-type] at a lemma at an UNTYPED run with the type wanted" (DOUBTED: `declCallType` checks
no argument and the reference's call of a lemma checks none either, so the arguments' membership in their domains came
from neither run), is DELETED (lead65, the general statement's sixth change, docs/31 D358): an unchecked run has a
boundary (RULING-65-UCENTRY), so the agreement at `⋆` is not owed there (`UcEntry.not_owed_tok`) and nothing asks the
untyped lemma call's type to be true. An unchecked run certifies nothing (D357). -/

/-- A type whose truth holds is the true proposition. -/
theorem eq_propTrue_of_true {X : TyM} (h : X.true) : X = TyM.prop True := by
  cases X with
  | t0 A c =>
    cases c with
    | prop P => exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => h⟩)
    | _ => exact h.elim
  | t1 _ _ => exact h.elim
  | t2 _ _ => exact h.elim

/-- **The step for the call of a lemma, DERIVED** (task 4 of lead62; re-derived by lead65, docs/31 D358): from 3 named
facts, (F1) `LemmaCallRunG`, (F2) `LemmaHeadG`, (F3) `LemmaCallTypeG`, with the reference's run (`runT_lemmaCall`,
PROVED), the elimination (`piTyAt0_elim_mem`, PROVED) and the head's membership (`GlobalsOk.mem`, which `Pre` carries).
At an UNTYPED run the type's truth is not owed (the run has a boundary, the value is `⋆`: `UcEntry.not_owed_tok`), so
(F3u) is gone. -/
theorem lemmaCallStep_of {K : RunCtx} {φ : Future} (hR : LemmaCallRunG K φ) (hH : LemmaHeadG K φ)
    (hT : LemmaCallTypeG K φ) : LemmaCallStepG K φ := by
  intro n ih Δ ρ g as hd hcur st st' typed hint v T? s π hue hQ hm htn hne _ hp hrt hr hS hv hab het hcho hhb hec hnh _ hD given
    hgc bh h
  obtain ⟨rfl, hkept, -, hsame, ρc, Δc, πc, stc, ws, tys, asR, sc, fT, ρ', Δ', -, hargs, hpt, hfT, hTsrc, hext', hTag,
    hp', hr', hlater, hgm⟩ :=
    hR n ih Δ ρ g as hd st st' typed hint given v T? s π bh hQ hm htn hne hp hrt hr hS hv hab het hcho hhb hec hnh hD hgc h
  obtain ⟨gd, ds, out, hfind, hty, hdata⟩ := hH Δ ρ π st s g as hd hp hr hQ
  -- (R1): the reference's run, the token at `prop True` at the entry state
  have hP : (K.C.global g).2.m = TyM.prop (piProp K.dm.read ds [] fun acc =>
      if out.isRef then False else (out.cod acc).true) := hty
  have hrun : runT { K with Δ := Δ } ρ φ st.tailNext (hintM { K with Δ := Δ } ρ hint) (.call (.const g) as hd) s =
      some ((.proof, .plain (TyM.prop True)), s) := by
    rw [runT_lemmaCall { K with Δ := Δ } ρ φ _ _ g as hd s hQ _ hP hcur, hargs]; rfl
  -- the head's membership
  have hmem : (K.C.global g).1 ∈ₛ[K.dm.read] piTyAt K.dm.read 0 ds out := by
    rw [← hty]; exact hp.ctx.globals.mem g gd hfind hcur
  refine ⟨⟨ρ', Δ', π, (.proof, .plain (TyM.prop True)), s, hext', hrun, by rw [meanV], ?_, rfl, hp', hr', laterOk_of_clear hlater, hgm,
    -- the twelfth change (lead90; `CallTempsG` deleted): the copy's restore leaves every temporary as it was
    TempsMean.of_pre hp hext' hsame⟩, hkept, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  -- (R3): the checker's type means the TRUE proposition
  intro T e hg
  obtain ⟨m, bh', st₂, hsrc⟩ := hTsrc T e
  have key : DomMembers K.dm.read ds (asR.map (·.1)) →
      StrAgree { K with Δ := Δc } ρc T (.plain (out.cod (asR.map (·.1)))) →
      StrAgree { K with Δ := Δ' } ρ' T (.plain (TyM.prop True)) := by
    intro hdm hag
    have htrue := piTyAt0_elim_mem K.dm.read ds out hdata _ _ hmem hdm
    have := hTag T e _ hag
    rw [eq_propTrue_of_true htrue] at this
    exact this
  rcases hsrc with ⟨-, hc⟩ | hc
  · obtain ⟨hdm, hag⟩ := hT Δc ρc πc stc st₂ sc g ws tys asR fT T m bh' ds out hpt hfT hty hc
    exact key hdm hag
  · -- untyped: nothing is owed at `⋆`
    rw [hc.1] at hue; exact absurd hg hue.not_owed_tok

end Ochr.Meaning.Steps.Form.LemmaCall

/-! ## The facts at `U := L(n)` and `V := Sy(n, Z, h)` (the model's halves, PROVED; the checker's guarded above) -/

namespace Ochr.Meaning.Steps.Form.LemmaCall.Accept

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Form.Top.LT Ochr.Meaning.Steps.Form.ColumnI Ochr.Meaning.Steps.LemmaCallElim

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **(F2) at `L`, PROVED** (at a context with `L` accepted and the table meeting `DecL`): `L`'s meaning's type is the
Π at sort `0` over `Nat` with `L`'s codomain, a data codomain. -/
theorem lemmaHead_L {st : MState} (hgl : GlobalsOk K st) (hdec : DecL K.D)
    (hfind : st.globals.find? (·.name == "L") = some gL) (hcur : K.cur.map (·.1) ≠ some "L") :
    (K.C.global "L").2.m = piTyAt K.dm.read 0 psI (outG K ρ φ [.nat] codL) ∧ (outG K ρ φ [.nat] codL).isRef = false :=
  ⟨by rw [hgl.ty "L" gL hfind hcur ρ]; exact (meanV_tPi_L K ρ hdec).trans (piTyL_true K ρ φ hdec).symm,
    outL_isRef K ρ φ⟩

/-- **(F3)'s model half at `U`, PROVED**: at the argument `n` meaning any number `k`, the argument is a member of `L`'s
domain, and the elimination from `L`'s membership gives the codomain `k = k` true. (The checker half: `callType` returns
`⊤`, the `True` declaration, whose meaning is the inhabited `prop (Nonempty …)`: read true, guarded above.) -/
theorem U_call_true {st : MState} (hgl : GlobalsOk K st) (hdec : DecL K.D)
    (hfind : st.globals.find? (·.name == "L") = some gL) (hcur : K.cur.map (·.1) ≠ some "L") (k : Nat) :
    DomMembers K.dm.read psI [.el0 Nat k] ∧ ((outG K ρ φ [.nat] codL).cod [.el0 Nat k]).true := by
  have hdm : DomMembers K.dm.read psI [.el0 Nat k] := ⟨rfl, fun i a d ha hd => by
    cases i with
    | zero =>
      simp only [psI, List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; exact ⟨k, rfl⟩
    | succ i => simp at ha⟩
  refine ⟨hdm, piTyAt0_elim_mem K.dm.read psI _ (outL_isRef K ρ φ) _ (K.C.global "L").1 ?_ hdm⟩
  rw [← (lemmaHead_L K ρ φ hgl hdec hfind hcur).1]
  exact hgl.mem "L" gL hfind hcur

end

section
variable (R : DataRead)

/-- `Sy`'s parameters `(a : Nat) (b : Nat) (h : Eq(Nat, a, b))`, as the reference reads them (`Eq`'s meaning is
`prop (va = vb)`, the `.eq` clause). -/
def dsSy : List PiDom :=
  [⟨false, fun _ => TyM.nat⟩, ⟨false, fun _ => TyM.nat⟩,
    ⟨false, fun acc => TyM.prop (acc.getD 0 .err = acc.getD 1 .err)⟩]

/-- `Sy`'s codomain `Eq(Nat, b, a)`. -/
def outSy : PiCod := ⟨false, fun acc => TyM.prop (acc.getD 1 .err = acc.getD 0 .err)⟩

/-- **`Sy`'s type means a TRUE proposition** (what `GlobalsOk.mem` gives once `Sy` is accepted). -/
theorem Sy_type_true : (piTyAt R 0 dsSy outSy).true := by
  refine piTyAt0_true_of R dsSy outSy rfl fun args hm => ?_
  obtain ⟨a, b, h, rfl⟩ := domMembers_three R rfl hm
  have hh : h ∈ₛ[R] TyM.prop (a = b) := hm.2 2 h _ rfl rfl
  exact (mem_prop R hh).symm

/-- **(F3)'s model half at `V`, PROVED**: at `n` meaning `k`, `Z` meaning `0`, and `h` meaning `•` where `h`'s type is
true (`k = 0`: the proof variable's step, `ProofVarTrueG`), the arguments are members of `Sy`'s domains and the
elimination from `Sy`'s membership gives the codomain `0 = k` true. -/
theorem V_call_true (k : Nat) (hk : Sem.el0 Nat k = Sem.el0 Nat 0) (v : Sem) (hSy : v ∈ₛ[R] piTyAt R 0 dsSy outSy) :
    DomMembers R dsSy [.el0 Nat k, .el0 Nat 0, .proof] ∧ (outSy.cod [.el0 Nat k, .el0 Nat 0, .proof]).true := by
  have hdm : DomMembers R dsSy [.el0 Nat k, .el0 Nat 0, .proof] := ⟨rfl, fun i a d ha hd => by
    match i, ha, hd with
    | 0, ha, hd =>
      simp only [dsSy, List.getElem?_cons_zero, Option.some.injEq] at ha hd; subst ha; subst hd; exact ⟨k, rfl⟩
    | 1, ha, hd =>
      simp only [dsSy, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; exact ⟨0, rfl⟩
    | 2, ha, hd =>
      simp only [dsSy, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; exact proof_mem_true R hk
    | n + 3, ha, _ => simp at ha⟩
  exact ⟨hdm, piTyAt0_elim_mem R dsSy outSy rfl _ v hSy hdm⟩

end

end Ochr.Meaning.Steps.Form.LemmaCall.Accept
