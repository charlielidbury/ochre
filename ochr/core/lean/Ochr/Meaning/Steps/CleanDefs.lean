import Ochr.Meaning.Steps.FormKern
import Ochr.Meaning.Steps.Machine.Defs

/-!
# Clean values and states: what the whole-checker theorem `MachineClean` keeps (lead54, 2026-11-29; docs/31 D310, D311)

The orchestrator's ruling on D310: (K′) on a predicate "clean", not `Inv` itself. "Clean" is the part of the checker's
invariant that composes across function boundaries: per value, monotone in the counter of unknowns (a value clean at a
state is clean at every state grown from it) and insensitive to duplication (a value held in Ω and read in place, or held
in flight, is clean in both). The borrow clauses of `Inv` (WF1: one borrow per label; WF2: a loan occurs once with its
borrow in Ω; WF3, WF12, WF14) are not of that kind: `borrowPlace` from a state meeting `Inv` ends with `p ↦ loan_l` and
RETURNS `borrow_l v`, so at its boundary WF2 fails and `Inv` holds only with the result in flight. They stay with the
simulation's steps, which hold the value in flight (`withTempT`).

* `ValClean n v`: `v` names only unknowns below `n` (WF6's content), has no misplaced `&` (WF8's), and no loan or
  mark where a type is held inside it (a `&`-sensitive position, docs/31 D329; a recorded capture type, D333).
* `TyClean n T`: a clean value that also holds no loan, anywhere, a sealed program's holes included (WF11's): what a
  TYPE must be (a stored, deferred or unknown's type, the goal, a record, a refinement, a global's type).
* `StClean st`: the counter is the number of typed unknowns (`CounterAligned`, D330), and every value the KERNEL holds is clean (`Kern` keeps it: `StClean.of_kern`): Ω's values (bindings'
  and temporaries'), the bindings' stored and deferred types, the unknowns' types, the goal, the refinements, the η and
  generalisation records, the globals (type, value, the holes' unknowns and types). Not read: the temporaries' stored
  types (the checker never reads them, D104), the conversion and [Rec] stacks (compared only), the deferred call's record
  (cleared when every evaluation starts, D130, and read only right after one: `eval`'s postcondition carries it), the
  editor's fields. `Steps/CleanAttack.lean` checks every one of these (and the four not read) at every recorded state.
* `CleanIn A x post`: anchored as the shape fact's `KeepsIn` (a private copy's exit restores values from a saved state
  read at or after the anchor): every successful run from a state grown from `A` and clean ends in one, and the result and
  end state meet `post`.
* `KeepsClean k`: at a clean value and a clean type, the continuation's every run keeps cleanliness (D310's form).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- An atom a TYPE may not hold and a value may: a loan, or a mark of a lent place (`lent_ℓ v`). -/
def loanAtom : Value → Bool
  | .loan _ | .gloan _ _ => true
  | _ => false

/-- **The `&`-sensitive positions of a value** (ONE definition, read by both `refMisplaced` and `loanMisplaced`): under
`&`, as a parameter of an inductive type or of a constructor value, as the type or a side of `Eq`, anywhere inside the
value (a sealed program's text and a closure's captures included); `P` is asked of the value at each. These are the
positions where a TYPE is read. -/
def _root_.Ochr.Value.sensAny (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .tRef A => P A
  | .tInd _ ps => ps.any P
  | .ind _ _ _ ps _ => ps.any P
  | .tEq A a b => P A || P a || P b
  | _ => false

/-- The checker's `refMisplaced` (WF8) is `sensAny` of "a borrow type": a borrow type at a sensitive position. -/
theorem refMisplaced_eq_sensAny (v : Value) : v.refMisplaced = v.sensAny Value.isRefV := rfl

/-- **The declared types a closure or Π-type records for its captures** (D82's `rd`), anywhere inside a value: `P` is
asked of each. These are stored TYPES held inside a value (`capture` records the captured binding's stored type), and
the one part of a value `Value.loans` does not walk (main's D156: its access test reads `Value.loans`). -/
def _root_.Ochr.Value.rdAny (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .clo _ _ rd | .tPi _ _ rd => rd.any fun e => P e.2
  | _ => false

/-- **Inside a closure or a Π-type, anywhere inside a value** (mc5, FINDING F8, RULING-mc5-5 and RULING-mc5-7, wording (b); docs/31
D414 (a)'s per-value clause for the lead lane): its captures, its code (the body included) and its recorded types. `P` is
asked of every atom there. `valType?` builds a closure's type from its captures and code, so a loan or a mark there would
be a loan in a TYPE; the evaluator's `fix` and `pi` arms test it where a closure or Π-type is made (proposed D167, the
stand-in `FixPiNoLoan`). -/
def _root_.Ochr.Value.closAny (P : Value → Bool) (v : Value) : Bool := v.anyAtom fun
  | .clo cs t rd | .tPi cs t rd => Value.anyAtomList P cs || t.anyAtom P || Value.anyAtomRd P rd
  | _ => false

/-- **A loan or a mark where a TYPE is held inside a value**: at a `&`-sensitive position (mc1, docs/31 D329, the ruling
(R-a): where a type is read, no loan sits; "clean" was not inductive without it: [End] substitutes a borrow's content,
whatever it is, where its loan was), or anywhere in a declared type a closure or Π-type records for its captures (mc2,
docs/31 D333: D156's access test reads `Value.loans`, which does not walk those types, so an erased read of a closure
whose recorded type held a loan would pass the test and return the loan; `capture` records only stored types, clean
TYPES, so every recorded type the checker makes is loan-free), or anywhere inside a closure or Π-type (mc5, FINDING F8,
RULING-mc5-7: `valType?` builds a closure's type from its captures and code; the builders test it, proposed D167, carried
as the stand-in `FixPiNoLoan`). -/
def _root_.Ochr.Value.loanMisplaced (v : Value) : Bool :=
  v.sensAny (·.anyAtom loanAtom) || v.rdAny (·.anyAtom loanAtom) || v.closAny loanAtom

/-- No misplaced `&` and no loan or mark at a `&`-sensitive position: the part of `ValClean` that does not read the
counter (D329: the second half added). -/
def RefOk (v : Value) : Prop := v.refMisplaced = false ∧ v.loanMisplaced = false

/-- **A clean value**: it names only unknowns below `n` (WF6's content), has no misplaced `&` (WF8's) and no loan or
mark at a `&`-sensitive position (docs/31 D329) or in a recorded capture type (D333). It may hold loans elsewhere (a
lender's place does). -/
def ValClean (n : Nat) (v : Value) : Prop := (∀ σ, v.hasAbs σ = true → σ < n) ∧ RefOk v

instance (v : Value) : Decidable (RefOk v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The borrow atom (mc13): `Value.hasBorrow` is the walk for it (`hasBorrow_eq`). -/
def borrowAtom : Value → Bool
  | .borrow _ _ => true
  | _ => false

theorem hasBorrow_eq (v : Value) : v.hasBorrow = v.anyAtom borrowAtom := rfl

/-- A value holding no borrow at all holds none below its root (mc12, side branch `mc12-inv`). -/
theorem bbr_of_noBorrow {v : Value} (h : v.hasBorrow = false) : v.borrowBelowRoot = false := by
  cases v <;> simp_all [Value.borrowBelowRoot, Value.hasBorrow, Value.anyAtom]

/-- **A clean type**: a clean value holding no loan anywhere, a sealed program's holes included (WF11's content), and
NO BORROW anywhere (mc13, design (α), RULING-mc12-4: D111 and D177, no borrow inside data, and a type is data; the
records, which are clean types, hold none either). -/
def TyClean (n : Nat) (T : Value) : Prop := ValClean n T ∧ (∀ l, T.hasLoan l = false) ∧ T.hasBorrow = false


/-- **A clean term**: its embedded values name only unknowns below `n` and have no misplaced `&` (`absBelow` and
`valsOk RefOk`, two counter-monotone halves), and NO BORROW BELOW AN EMBEDDED VALUE'S ROOT (mc13, design (α),
RULING-mc12-4: the root-sensitive clause on its own, not in `ValClean`, so the atom library stands; D177's table:
"an embedded value, a constant: the proof's clauses on terms and globals"). Stated as an ATOM WALK, which is the same
(`anyAtom_bbr_iff`): no part of an embedded value holds a borrow below its own root, so the term atom library and the
walk's sub-term step (`TermClean.of_sub`) carry it as one more atom. As `EvalAt`/`TailAt` stood they asked `absBelow` and the strict run's
`ValsP`, which admits a misplaced `&` (`⟦&A⟧ = ⟦A⟧`, `Value.mean`'s `.tRef` clause; docs/31 D311). -/
def TermClean (n : Nat) (t : Term) : Prop :=
  t.absBelow n ∧ t.valsOk RefOk ∧ t.anyAtom Value.borrowBelowRoot = false

/-- An optional type, clean when present. -/
def OptTyClean (n : Nat) (T? : Option Value) : Prop := ∀ T, T? = some T → TyClean n T

/-- A clean global: its type a clean type, its value clean, every hole it records below `n` at a clean type; and (mc6,
FINDING F10, RULING-mc6-1 and RULING-mc6-2) A GLOBAL HOLDS NO LOAN AND NO MARK anywhere in its record: its type (a clean TYPE), its
value, and a function global's term (`fn?`, the text a call of it runs: clean, as a term's embedded values are, and
holding no loan or mark, which F8b's door would let into a type). Before, "clean" asked only that the value be a clean
VALUE (a loan at a position where no type is read was allowed) and nothing of the term; the evaluator's constant arm
returns the value untested, so `Eq(Nat, g, σ0)` at `g := S(loan_1)` was the type `Eq(Nat, S(loan_1), σ0)`. The block never
writes a global (only `Check.checkDef` does), so its steps keep the clause as they keep the rest; the top level
establishes it where a global is recorded (proposed D169, a checker assertion there). A global's value holds NO BORROW
BELOW ITS ROOT (mc13, design (α): the constant arm returns it as it is). -/
def GDefClean (n : Nat) (g : GDef) : Prop :=
  TyClean n g.ty ∧ ValClean n g.val ∧ (∀ σ T, (σ, T) ∈ g.absTys → σ < n ∧ TyClean n T) ∧
    g.val.anyAtom loanAtom = false ∧ g.val.borrowBelowRoot = false ∧
    ∀ f, g.fn? = some f → TermClean n f ∧ f.anyAtom loanAtom = false

/-- **A clean state**: every value its kernel holds is clean, at the number of typed unknowns. Read through `env.erase`
(Ω without the temporaries' stored types), so a state with the same kernel is clean alike (`StClean.of_kern`). A
refinement or η record is also NOT A BORROW TYPE (mc3, RULING-mc3-1 (F2), docs/31: as first stated a clean state could
record `σ := &Nat`, and `renormAll` (`canonNeutral`, a record's expansion) put it under `Box(·)`, guarded at
`Machine/Clean/Attack.lean`, `CleanAtk.MC3`; every record the checker writes is `refine`'s, whose precondition gives it).
A refinement record also holds NO LOAN AND NO MARK (mc9, RULING-mc9-3 and RULING-mc9-6: `refine`'s test, D171; what the third
whole-checker fact's corollary needs of a clean state, `RefsLF`); that conjunct implies `TyClean`'s loan half (`∀ l,
r.hasLoan l = false`), left in place. The [Rec] stack's functions are clean values and their entries name unknowns
below the counter (mc10, RULING-mc10-4: `recHead`, D162, returns a [Rec] entry's function as a call's head; the clause
was in the Boolean mirror and not here, so the sweep measured more than the statement said: FINDING, a clean state
whose [Rec] entry held `fix g : Nat := σ7` returned it). THE MIRRORS LIST THE SAME FIELDS: `CleanAttack.fails` and the
sweep's `stCleanViols` check exactly these clauses (the frames' values, stored and deferred types; the unknowns' types;
the goal; the refinement, η and generalisation records; the globals; the counter; the [Rec] stack); a field neither
checks (`tempTys`, `callTyLater`, `convStack`) reaches no value, each with its reason at `CleanAttack.fails`.
NO BORROW INSIDE DATA (mc13, design (α), RULING-mc12-4; D111, D177): every value Ω holds, a binding's or a temporary's,
holds no borrow below its root (the root-sensitive clause on its own, beside `ValClean`; a deferred type's arguments
too, a call's arguments, which `mapState` substitutes into), and a [Rec] entry's function
holds no borrow at all (door G: `closeCall` embeds it as [Close]'s head; its one writer, `checkFix`, pushes a function);
the types and records hold none through `TyClean`. -/
def StClean (st : MState) : Prop :=
  (∀ fr ∈ st.env.erase.toList, (∀ v ∈ fr.temps.toList, ValClean st.absTy.size v ∧ v.borrowBelowRoot = false) ∧
    ∀ b ∈ fr.binds.toList, (ValClean st.absTy.size b.val ∧ b.val.borrowBelowRoot = false) ∧
      (∀ T, b.ty = some T → TyClean st.absTy.size T) ∧
      ∀ P ws j, b.lazyTy = some (P, ws, j) → TyClean st.absTy.size P ∧
        ∀ w ∈ ws, ValClean st.absTy.size w ∧ w.borrowBelowRoot = false) ∧
  (∀ T ∈ st.absTy.toList, TyClean st.absTy.size T) ∧
  (∀ G, st.goal = some G → TyClean st.absTy.size G) ∧
  (∀ σ r, (σ, r) ∈ st.refs → σ < st.absTy.size ∧ TyClean st.absTy.size r ∧ r.isRefV = false ∧ r.hasLoanOrMark = false) ∧
  (∀ σ r, (σ, r) ∈ st.etaRefs → σ < st.absTy.size ∧ TyClean st.absTy.size r ∧ r.isRefV = false) ∧
  (∀ m σ, (m, σ) ∈ st.neutrals → σ < st.absTy.size ∧ TyClean st.absTy.size m) ∧
  (∀ g ∈ st.globals, GDefClean st.absTy.size g) ∧
  CounterAligned st ∧
  (∀ r ∈ st.recStack, ValClean st.absTy.size r.fn ∧ r.fn.hasBorrow = false ∧
    ∀ o ∈ r.entries.toList, ∀ i, o = some i → i < st.absTy.size)

/-- A state with the same kernel is clean alike. -/
theorem StClean.of_kern {st st' : MState} (hk : Kern st st') (h : StClean st) : StClean st' := by
  unfold StClean CounterAligned at *
  rw [← hk.env, ← hk.absTy, ← hk.goal, ← hk.refs, ← hk.etaRefs, ← hk.neutrals, ← hk.globals, ← hk.nextAbs, ← hk.recStack]
  exact h

/-- No optional type at all is clean. -/
theorem optTyClean_none (n : Nat) : OptTyClean n none := fun _ h => by cases h

theorem OptTyClean.mono {n n' : Nat} {T? : Option Value} (h : OptTyClean n T?) (hn : n ≤ n') : OptTyClean n' T? :=
  fun T hT => let ⟨⟨h1, h2⟩, h3⟩ := h T hT; ⟨⟨fun σ hσ => Nat.lt_of_lt_of_le (h1 σ hσ) hn, h2⟩, h3⟩

/-- **A clean hint** (mc9, RULING-mc9-8): a clean TYPE, or a DEFERRED hint (D124's `hintLater P ws`: a called body's
declared codomain at its arguments, a thunk) of a clean TYPE `P` and clean VALUES `ws`. The checker tests the thunk's
content where it can reach a type: where it is forced (`forceHint` → `declCallType` → `evalType`, erased: D156's
[Access]) and where it is closed over (`closeBlock`'s function, D167), not where it is built. The deferred arguments
hold NO BORROW (mc13, design (α), door H: `closeBlock` embeds the thunk as a value; the checker builds it only when no
argument is a borrow, `evalCall`, D124). -/
def HintClean (n : Nat) (h : Option Value) : Prop :=
  OptTyClean n h ∨ ∃ P ws, h = some (hintLater P ws) ∧ TyClean n P ∧ ∀ w ∈ ws.toList, ValClean n w ∧ w.hasBorrow = false

theorem HintClean.of_optTyClean {n : Nat} {h : Option Value} (hc : OptTyClean n h) : HintClean n h := Or.inl hc

theorem HintClean.none (n : Nat) : HintClean n none := Or.inl (optTyClean_none n)

theorem HintClean.ite {n : Nat} {h : Option Value} (c : Bool) (hc : HintClean n h) :
    HintClean n (if c then h else Option.none) := by
  cases c
  · rw [if_neg (by decide)]; exact HintClean.none n
  · rw [if_pos rfl]; exact hc

/-! ## The entry condition on embedded values (lead73, docs/31 D385)

# The entry condition on embedded values (lead73, 2026-12-02; docs/31 D385)

A term can EMBED values (`Term.val`: a closure's code, a sealed program's text, the terms the checker builds); the step
for an embedded value (`StepVal`) returns it as it is, so the value must meet, on entry, every clause of the checker's
invariant `Form.Inv` that the conclusion asks of the value in flight (`Out`'s `Pre (st'.withTempT v T?)`). As the
general statement stood (through lead72), the entry conditions on embedded values (`EvalClean.vals`, `TailAt`'s
`valsOk RefOk`, `absBelow`) covered some of those clauses and not others, and `StepVal` was FALSE as stated (docs/31
D383, D384: at `.val (MkB(borrow_0 Z))`).

**The per-value clauses of `Inv`** (each "every value of Ω, and every atom inside it, …", so asked of the value in flight):
(WF1) no borrow below a position's root; (WF4) no closure or Π-type capturing a borrow or `⊥`, no open sealed program;
(WF8, first part) no misplaced `&`; (WF10) no constructor value without its parameters; (WF15) no recorded reading
holding a loan or a mark; (WF16) no sealed program reading the hint at a tail; (N) (`ShapeFacts.ctors`) no constructor
of a `Prop`-sorted, undeclared or `Nat`-named declaration. Two more read the counters: (WF6) the unknowns named are
typed (`absBelow`, kept as its own entry condition) and the labels below `nextLoan`.

**The clauses about the state as a whole**, which cannot be asked of an embedded value as they stand: (WF1, second part)
one borrow per label; (WF2) every loan outside a sealed program live, and occurring once; (WF3) no cycle of loans under
borrows; (WF12), (WF14) the sites of live borrows; (L) (`ShapeFacts.loans`) every loan and mark of a live borrow. What
the conclusion needs instead, of the value in flight: that it adds no borrow (WF1, WF3, and `Out`'s label clause: the
reference's `.val` gives an embedded value no label), no loan outside a sealed program (WF2) and no loan or mark
anywhere ((L), WF12, WF14: a site at the new position). An embedded value can be asked NONE: no borrow, no loan, no mark
(`labelAtom`), the checker's own D156 test (`Value.hasLoanOrMark`) and more. A `lent` mark is not a loan (it is the
LENDER's side, static ends): kept apart in the atom, both excluded. The rest of `Inv` (WF11, (K), the readings' clauses,
`ShapeFacts`' place clauses) is about bindings, types, records and places, not about a value in flight.

So ONE predicate, `EmbOk Γ v`: no atom of `v` is `embBad Γ`, the union of those clauses' own atoms (and `RefOk`'s, which
the clean-value predicate asks and which no loan already gives). Every per-value clause is a projection (`EmbOk.noBorrow`
… `EmbOk.ctors`), and `RefOk` (what `EvalClean.vals` asked) is one too (`EmbOk.refOk`).
-/

/-- (WF8)'s atom: `&` out of place here (`Value.refMisplaced v = v.anyAtom refAtom`, by definition). -/
def refAtom : Value → Bool
  | .tRef A => A.isRefV
  | .tInd _ ps => ps.any Value.isRefV
  | .ind _ _ _ ps _ => ps.any Value.isRefV
  | .tEq A a b => A.isRefV || a.isRefV || b.isRefV
  | _ => false

theorem refMisplaced_eq_refAtom (v : Value) : v.refMisplaced = v.anyAtom refAtom := rfl

/-- The atoms that name a label: a borrow (WF1's), a loan (WF2's), a mark `lent_ℓ` ((L)'s; a mark is not a loan). -/
def labelAtom : Value → Bool
  | .borrow _ _ | .loan _ | .gloan _ _ => true
  | _ => false

/-- (WF15)'s atom, and `RefOk`'s second (`Value.rdAny`'s at `loanAtom`): a closure or Π-type recording a declared type
that holds a loan or a mark. -/
def rdAtom : Value → Bool
  | .clo _ _ rd | .tPi _ _ rd => rd.any fun e => e.2.anyAtom loanAtom
  | _ => false

/-- `RefOk`'s first loan atom (`Value.sensAny`'s at `loanAtom`): a loan or a mark at a `&`-sensitive position. -/
def sensLoanAtom : Value → Bool
  | .tRef A => A.anyAtom loanAtom
  | .tInd _ ps => ps.any (·.anyAtom loanAtom)
  | .ind _ _ _ ps _ => ps.any (·.anyAtom loanAtom)
  | .tEq A a b => A.anyAtom loanAtom || a.anyAtom loanAtom || b.anyAtom loanAtom
  | _ => false

/-- `RefOk`'s third loan atom (`Value.closAny`'s at `loanAtom`, mc5, F8): a closure or Π-type holding a loan or a mark
anywhere (captures, code, recorded types). -/
def closAtom : Value → Bool
  | .clo cs t rd | .tPi cs t rd =>
    Value.anyAtomList loanAtom cs || t.anyAtom loanAtom || Value.anyAtomRd loanAtom rd
  | _ => false

theorem anyAtomRd_eq_any (P : Value → Bool) : ∀ (rd : List (DeclInfo × Value)),
    Value.anyAtomRd P rd = rd.any fun e => e.2.anyAtom P
  | [] => by simp [Value.anyAtomRd]
  | (_, a) :: rd => by simp [Value.anyAtomRd, anyAtomRd_eq_any P rd]

/-- (WF16)'s atom: a sealed program reading the hint at a tail. -/
def sealedHintAtom (Γ : List IndDecl) (a : Value) : Bool := a.isSealed && !a.topHintFree Γ

/-- **An atom an embedded value may not hold**: the union of the atoms of `Inv`'s per-value clauses (WF1, WF4, WF8,
WF10, WF15, WF16, (N)) and of what the state-whole clauses need of a value in flight (WF2, (L), WF12, WF14: no label). -/
def embBad (Γ : List IndDecl) (a : Value) : Bool :=
  labelAtom a || a.badCapture || refAtom a || a.bareCtor Γ || rdAtom a || sensLoanAtom a || sealedHintAtom Γ a ||
    dataCtorBad Γ a

/-- **A value meets every per-value clause of the checker's invariant, as an embedded value must** (docs/31 D385). -/
def EmbOk (Γ : List IndDecl) (v : Value) : Prop := v.anyAtom (embBad Γ) = false

instance (Γ : List IndDecl) (v : Value) : Decidable (EmbOk Γ v) := inferInstanceAs (Decidable (_ = _))

theorem anyAtom_false_of {P Q : Value → Bool} (h : ∀ a, P a = true → Q a = true) {v : Value}
    (hq : v.anyAtom Q = false) : v.anyAtom P = false := by
  cases hp : v.anyAtom P
  · rfl
  · rw [Value.anyAtom_mono h v hp] at hq; cases hq

/-! ## An atom of an atom is an atom (mc5, F8: `closAny` asks a predicate of atoms inside a closure's parts) -/

mutual
theorem _root_.Ochr.Value.anyAtom_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (v : Value), v.anyAtom P = true → v.anyAtom Q = true
  | v, hv => by
    cases v with
    | succ w | tRef w | borrow _ w | gloan _ w | sealed w | tInd _ w =>
      simp only [Value.anyAtom, Bool.or_eq_true_iff] at hv
      rcases hv with hv | hv
      · exact h _ hv
      · simp only [Value.anyAtom, Bool.or_eq_true_iff]
        first
          | exact .inr (Value.anyAtom_bind h _ hv)
          | exact .inr (Term.anyAtom_bind h _ hv)
          | exact .inr (Value.anyAtomList_bind h _ hv)
    | tEq A a b =>
      simp only [Value.anyAtom, Bool.or_eq_true_iff] at hv
      rcases hv with hv | (hv | hv) | hv
      · exact h _ hv
      all_goals simp only [Value.anyAtom, Bool.or_eq_true_iff]
      · exact .inr (.inl (.inl (Value.anyAtom_bind h _ hv)))
      · exact .inr (.inl (.inr (Value.anyAtom_bind h _ hv)))
      · exact .inr (.inr (Value.anyAtom_bind h _ hv))
    | clo cs t rd | tPi cs t rd =>
      simp only [Value.anyAtom, Bool.or_eq_true_iff] at hv
      rcases hv with hv | (hv | hv) | hv
      · exact h _ hv
      all_goals simp only [Value.anyAtom, Bool.or_eq_true_iff]
      · exact .inr (.inl (.inl (Value.anyAtomList_bind h _ hv)))
      · exact .inr (.inl (.inr (Term.anyAtom_bind h _ hv)))
      · exact .inr (.inr (Value.anyAtomRd_bind h _ hv))
    | ind _ _ _ ps fs =>
      simp only [Value.anyAtom, Bool.or_eq_true_iff] at hv
      rcases hv with hv | hv | hv
      · exact h _ hv
      all_goals simp only [Value.anyAtom, Bool.or_eq_true_iff]
      · exact .inr (.inl (Value.anyAtomList_bind h _ hv))
      · exact .inr (.inr (Value.anyAtomList_bind h _ hv))
    | zero | unit | gfn _ | loan _ | bot | abs _ | proof | tNat | tUnit | sort _ =>
      simp only [Value.anyAtom, Bool.or_eq_true_iff, Bool.or_false] at hv
      exact h _ hv

theorem _root_.Ochr.Value.anyAtomList_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (vs : List Value), Value.anyAtomList P vs = true → Value.anyAtomList Q vs = true
  | [], hv => by simp [Value.anyAtomList] at hv
  | v :: vs, hv => by
    simp only [Value.anyAtomList, Bool.or_eq_true_iff] at hv ⊢
    rcases hv with hv | hv
    · exact .inl (Value.anyAtom_bind h v hv)
    · exact .inr (Value.anyAtomList_bind h vs hv)

theorem _root_.Ochr.Value.anyAtomRd_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (rd : List (DeclInfo × Value)), Value.anyAtomRd P rd = true → Value.anyAtomRd Q rd = true
  | [], hv => by simp [Value.anyAtomRd] at hv
  | (_, v) :: rd, hv => by
    simp only [Value.anyAtomRd, Bool.or_eq_true_iff] at hv ⊢
    rcases hv with hv | hv
    · exact .inl (Value.anyAtom_bind h v hv)
    · exact .inr (Value.anyAtomRd_bind h rd hv)

theorem _root_.Ochr.Term.anyAtom_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (t : Term), t.anyAtom P = true → t.anyAtom Q = true
  | t, ht => by
    cases t <;> simp only [Term.anyAtom, Bool.or_eq_true_iff] at ht ⊢ <;> (try exact absurd ht Bool.false_ne_true)
    all_goals first
      | exact Value.anyAtom_bind h _ ht
      | exact Term.anyAtom_bind h _ ht
      | exact Term.anyAtomList_bind h _ ht
      | exact Term.anyAtomArms_bind h _ ht
      | (rcases ht with ht | ht
         · exact .inl (Term.anyAtom_bind h _ ht)
         · exact .inr (Term.anyAtom_bind h _ ht))
      | (rcases ht with ht | ht
         · exact .inl (Term.anyAtomList_bind h _ ht)
         · exact .inr (Term.anyAtom_bind h _ ht))
      | (rcases ht with ht | ht
         · exact .inl (Term.anyAtom_bind h _ ht)
         · exact .inr (Term.anyAtomList_bind h _ ht))
      | (rcases ht with ht | ht
         · exact .inl (Term.anyAtomList_bind h _ ht)
         · exact .inr (Term.anyAtomList_bind h _ ht))
      | (rcases ht with (ht | ht) | ht
         · exact .inl (.inl (Term.anyAtom_bind h _ ht))
         · exact .inl (.inr (Term.anyAtom_bind h _ ht))
         · exact .inr (Term.anyAtom_bind h _ ht))
      | (rcases ht with (ht | ht) | ht
         · exact .inl (.inl (Term.anyAtomList_bind h _ ht))
         · exact .inl (.inr (Term.anyAtom_bind h _ ht))
         · exact .inr (Term.anyAtom_bind h _ ht))

theorem _root_.Ochr.Term.anyAtomList_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (ts : List Term), Term.anyAtomList P ts = true → Term.anyAtomList Q ts = true
  | [], ht => by simp [Term.anyAtomList] at ht
  | t :: ts, ht => by
    simp only [Term.anyAtomList, Bool.or_eq_true_iff] at ht ⊢
    rcases ht with ht | ht
    · exact .inl (Term.anyAtom_bind h t ht)
    · exact .inr (Term.anyAtomList_bind h ts ht)

theorem _root_.Ochr.Term.anyAtomArms_bind {P Q : Value → Bool} (h : ∀ a, P a = true → a.anyAtom Q = true) :
    ∀ (as : List (Hint × Term)), Term.anyAtomArms P as = true → Term.anyAtomArms Q as = true
  | [], ht => by simp [Term.anyAtomArms] at ht
  | (_, t) :: as, ht => by
    simp only [Term.anyAtomArms, Bool.or_eq_true_iff] at ht ⊢
    rcases ht with ht | ht
    · exact .inl (Term.anyAtom_bind h t ht)
    · exact .inr (Term.anyAtomArms_bind h as ht)
end

/-- No atom anywhere satisfies `P`, so none inside a closure's or Π-type's type part does. -/
theorem closAny_false_of {P : Value → Bool} {v : Value} (h : v.anyAtom P = false) : v.closAny P = false := by
  refine Bool.eq_false_iff.2 fun hv => ?_
  have h2 := Value.anyAtom_bind (Q := P) (fun a ha => ?_) v hv
  · rw [h] at h2; exact Bool.false_ne_true h2
  · split at ha <;> simp only [Value.anyAtom, Term.anyAtom, Bool.or_eq_true_iff, or_assoc, Bool.false_eq_true] at ha ⊢
    all_goals first
      | (rcases ha with ha | ha | ha | ha <;> simp [ha])
      | (rcases ha with ha | ha | ha <;> simp [ha])
      | (rcases ha with ha | ha <;> simp [ha])

section
variable {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v)
include h

/-- (WF1) at the value, whatever its root (an embedded value is never a position's root: below it is everywhere). -/
theorem EmbOk.noBorrow : v.hasBorrow = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

/-- No loan and no mark anywhere (the checker's D156 test). -/
theorem EmbOk.noLoanOrMark : v.hasLoanOrMark = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

theorem EmbOk.hasLoan (l : Nat) : v.hasLoan l = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

/-- (WF4) at the value. -/
theorem EmbOk.wf4 : v.anyAtom Value.badCapture = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- (WF8) at the value. -/
theorem EmbOk.wf8 : v.refMisplaced = false :=
  (refMisplaced_eq_refAtom v).trans (anyAtom_false_of (fun a ha => by simp [embBad, ha]) h)

/-- (WF10) at the value. -/
theorem EmbOk.wf10 : v.anyAtom (Value.bareCtor Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- (WF15) at the value. -/
theorem EmbOk.wf15 (l : Nat) : v.anyAtom (Value.rdLoan l) = false :=
  anyAtom_false_of (fun a ha => by
    have hr : rdAtom a = true := by
      cases a <;> simp only [Value.rdLoan, rdAtom] at ha ⊢ <;>
        first
          | exact absurd ha (by decide)
          | (rw [← anyAtomRd_eq_any]; exact Value.anyAtomRd_mono (fun x hx => by cases x <;> simp_all [loanAtom]) _ ha)
    simp [embBad, hr]) h

/-- (WF16) at the value. -/
theorem EmbOk.wf16 : v.anyAtom (fun a => a.isSealed && !a.topHintFree Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, sealedHintAtom, ha]) h

/-- (N) at the value. -/
theorem EmbOk.ctors : v.anyAtom (dataCtorBad Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- What `EvalClean.vals` asked: no misplaced `&`, no loan or mark at a `&`-sensitive position or a recorded type. -/
theorem EmbOk.refOk : RefOk v := by
  refine ⟨h.wf8, ?_⟩
  have h1 : v.sensAny (·.anyAtom loanAtom) = false :=
    anyAtom_false_of (fun a ha => by
      have : sensLoanAtom a = true := by cases a <;> simp_all [sensLoanAtom]
      simp [embBad, this]) h
  have h2 : v.rdAny (·.anyAtom loanAtom) = false :=
    anyAtom_false_of (fun a ha => by
      have : rdAtom a = true := by cases a <;> simp_all [rdAtom]
      simp [embBad, this]) h
  have h3 : v.closAny loanAtom = false :=
    closAny_false_of (anyAtom_false_of (fun a ha => by cases a <;> simp_all [loanAtom, embBad, labelAtom]) h)
  simp [Value.loanMisplaced, h1, h2, h3]

end

mutual
/-- `valsOk` is monotone in its predicate. -/
theorem valsOk_mono {P Q : Value → Prop} (h : ∀ v, P v → Q v) : ∀ (t : Term), t.valsOk P → t.valsOk Q
  | .val v, hv => ⟨h v hv.1, valsOkSealed_mono h v hv.2⟩
  | .assign _ t, hv | .succ t, hv | .ref t, hv => valsOk_mono h t hv
  | .letIn _ t u, hv | .seq t u, hv | .cong t u, hv | .ascribe t u, hv => ⟨valsOk_mono h t hv.1, valsOk_mono h u hv.2⟩
  | .matchNat _ z s, hv => ⟨valsOk_mono h z hv.1, valsOk_mono h s hv.2⟩
  | .pi _ ds c, hv => ⟨valsOkList_mono h ds hv.1, valsOk_mono h c hv.2⟩
  | .fix _ _ ds c _ b, hv => ⟨valsOkList_mono h ds hv.1, valsOk_mono h c hv.2.1, valsOk_mono h b hv.2.2⟩
  | .call f as _, hv => ⟨valsOk_mono h f hv.1, valsOkList_mono h as hv.2⟩
  | .eq a b c, hv | .id a b c, hv => ⟨valsOk_mono h a hv.1, valsOk_mono h b hv.2.1, valsOk_mono h c hv.2.2⟩
  | .prim _ as, hv | .tind _ as, hv => valsOkList_mono h as hv
  | .ctor _ _ _ ps as, hv => ⟨valsOkList_mono h ps hv.1, valsOkList_mono h as hv.2⟩
  | .matchInd _ _ arms, hv => valsOkArms_mono h arms hv
  | .place _, _ | .borrow _, _ | .const _, _ | .sort _, _ | .nat, _ | .zero, _ | .unit, _ | .tt, _ => trivial

/-- Inside a sealed block's head (lead102: `valsOk` descends there). -/
theorem valsOkSealed_mono {P Q : Value → Prop} (h : ∀ v, P v → Q v) : ∀ (v : Value), v.valsOkSealed P → v.valsOkSealed Q
  | v, hv => by
    rw [Value.valsOkSealed.eq_def] at hv ⊢
    revert hv
    split
    · rename_i c body rd
      intro hv
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact ⟨valsOk_mono h body hv.1, valsOk_mono h c hv.2⟩
    · intro; trivial

theorem valsOkList_mono {P Q : Value → Prop} (h : ∀ v, P v → Q v) : ∀ (ts : List Term),
    Term.valsOkList P ts → Term.valsOkList Q ts
  | [], _ => trivial
  | t :: ts, hv => ⟨valsOk_mono h t hv.1, valsOkList_mono h ts hv.2⟩

theorem valsOkArms_mono {P Q : Value → Prop} (h : ∀ v, P v → Q v) : ∀ (arms : List (Hint × Term)),
    Term.valsOkArms P arms → Term.valsOkArms Q arms
  | [], _ => trivial
  | (_, t) :: ts, hv => ⟨valsOk_mono h t hv.1, valsOkArms_mono h ts hv.2⟩
end

/-- **A clean start for an evaluation** (lead55, docs/31 D312; the entry condition `EvalAt` and its column forms ask,
as `TailAt` asks `StClean` and `RefOk`): the state is clean, no embedded value of the term has a misplaced `&` (with
`absBelow`, which `EvalAt` asks beside it, this is `TermClean`), and the hint, where one is handed, is a clean type.
Exactly what `MachineClean.eval` asks of a run's start, so a step that has a sub-run of `eval` gets the sub-run's
returned value, type and end state clean from it. `RefOk` is not folded into the strict run's `ValsP`: that predicate is
about meanings, which do not see a misplaced `&` (`⟦&A⟧ = ⟦A⟧`). -/
structure EvalClean (Γ : List IndDecl) (st : MState) (t : Term) (hint : Option Value) : Prop where
  clean : StClean st
  /-- every embedded value meets the invariant's per-value clauses (lead73, docs/31 D385; `RefOk` before, which
  `EmbOk.refOk` gives back) -/
  vals : t.valsOk (EmbOk Γ)
  hintC : HintClean st.absTy.size hint

/-- A state with the same kernel starts an evaluation as cleanly. -/
theorem EvalClean.of_kern {Γ : List IndDecl} {st st' : MState} {t : Term} {hint : Option Value} (hk : Kern st st')
    (h : EvalClean Γ st t hint) : EvalClean Γ st' t hint :=
  ⟨h.clean.of_kern hk, h.vals, by rw [← hk.absTy]; exact h.hintC⟩

/-- What `EvalClean.vals` asked before (lead55): no misplaced `&` in an embedded value. -/
theorem EvalClean.refOk {Γ : List IndDecl} {st : MState} {t : Term} {hint : Option Value} (h : EvalClean Γ st t hint) :
    t.valsOk RefOk :=
  valsOk_mono (fun _ hv => EmbOk.refOk hv) t h.vals

/-- No part of a value holding no borrow holds one below its own root (mc13). -/
theorem anyAtom_bbr_of_nb {v : Value} (h : v.anyAtom borrowAtom = false) : v.anyAtom Value.borrowBelowRoot = false := by
  cases e : v.anyAtom Value.borrowBelowRoot
  · rfl
  · have := Value.anyAtom_bind (Q := borrowAtom) (fun a ha => by
      cases e' : a.anyAtom borrowAtom
      · rw [bbr_of_noBorrow e'] at ha; cases ha
      · rfl) v e
    rw [h] at this; cases this

/-- The same for a term's embedded values (mc13). -/
theorem termAnyAtom_bbr_of_nb {t : Term} (h : t.anyAtom borrowAtom = false) : t.anyAtom Value.borrowBelowRoot = false := by
  cases e : t.anyAtom Value.borrowBelowRoot
  · rfl
  · have := Term.anyAtom_bind (Q := borrowAtom) (fun a ha => by
      cases e' : a.anyAtom borrowAtom
      · rw [bbr_of_noBorrow e'] at ha; cases ha
      · rfl) t e
    rw [h] at this; cases this

/-- **No part of a value holds a borrow below its own root exactly when the value holds none below its root** (mc13: a
part below the root of a value with no borrow below its root holds no borrow at all). -/
theorem anyAtom_bbr_iff {v : Value} : v.anyAtom Value.borrowBelowRoot = false ↔ v.borrowBelowRoot = false := by
  constructor
  · intro h; cases v <;> simp_all [Value.anyAtom]
  · intro h
    cases v with
    | borrow l w =>
      simp only [Value.anyAtom, Bool.or_eq_false_iff]
      exact ⟨h, anyAtom_bbr_of_nb (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using h)⟩
    | _ => exact anyAtom_bbr_of_nb (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using h)

mutual
/-- A per-value atom walk that finds nothing at each embedded value finds nothing in the term (mc13). -/
theorem anyAtom_of_valsOk {P : Value → Bool} : ∀ (t : Term), t.valsOk (fun v => v.anyAtom P = false) → t.anyAtom P = false
  | .val v, h => by simpa only [Term.anyAtom] using h.1
  | .assign _ u, h | .succ u, h | .ref u, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact anyAtom_of_valsOk u h
  | .letIn _ u w, h | .seq u w, h | .cong u w, h | .ascribe u w, h | .matchNat _ u w, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtom_of_valsOk u h.1, anyAtom_of_valsOk w h.2⟩
  | .pi _ ds c, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtomList_of_valsOk ds h.1, anyAtom_of_valsOk c h.2⟩
  | .fix _ _ ds c _ b, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨anyAtomList_of_valsOk ds h.1, anyAtom_of_valsOk c h.2.1⟩, anyAtom_of_valsOk b h.2.2⟩
  | .call f as _, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtom_of_valsOk f h.1, anyAtomList_of_valsOk as h.2⟩
  | .eq a b c, h | .id a b c, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨anyAtom_of_valsOk a h.1, anyAtom_of_valsOk b h.2.1⟩, anyAtom_of_valsOk c h.2.2⟩
  | .ctor _ _ _ ps as, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtomList_of_valsOk ps h.1, anyAtomList_of_valsOk as h.2⟩
  | .prim _ as, h | .tind _ as, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact anyAtomList_of_valsOk as h
  | .matchInd _ _ as, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact anyAtomArms_of_valsOk as h
  | .place _, _ | .borrow _, _ | .const _, _ | .sort _, _ | .nat, _ | .zero, _ | .unit, _ | .tt, _ => by
    simp [Term.anyAtom]
termination_by structural t => t

theorem anyAtomList_of_valsOk {P : Value → Bool} :
    ∀ (ts : List Term), Term.valsOkList (fun v => v.anyAtom P = false) ts → Term.anyAtomList P ts = false
  | [], _ => by simp [Term.anyAtomList]
  | t :: ts, h => by
    simp only [Term.valsOkList, Term.anyAtomList, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtom_of_valsOk t h.1, anyAtomList_of_valsOk ts h.2⟩
termination_by structural ts => ts

theorem anyAtomArms_of_valsOk {P : Value → Bool} :
    ∀ (as : List (Hint × Term)), Term.valsOkArms (fun v => v.anyAtom P = false) as → Term.anyAtomArms P as = false
  | [], _ => by simp [Term.anyAtomArms]
  | (_, t) :: ts, h => by
    simp only [Term.valsOkArms, Term.anyAtomArms, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyAtom_of_valsOk t h.1, anyAtomArms_of_valsOk ts h.2⟩
termination_by structural as => as
end

/-- An entry term's embedded values hold no borrow at all (D385's `EmbOk`), so none below a root (mc13: `TermClean`'s
third conjunct). -/
theorem EvalClean.bbr {Γ : List IndDecl} {st : MState} {t : Term} {hint : Option Value} (h : EvalClean Γ st t hint) :
    t.anyAtom Value.borrowBelowRoot = false :=
  anyAtom_of_valsOk t (valsOk_mono (fun _ hv => anyAtom_bbr_of_nb (EmbOk.noBorrow hv)) t h.vals)

/-- The same at any term whose embedded values meet D385's clauses (mc13). -/
theorem embOk_bbr {Γ : List IndDecl} {t : Term} (h : t.valsOk (EmbOk Γ)) : t.anyAtom Value.borrowBelowRoot = false :=
  anyAtom_of_valsOk t (valsOk_mono (fun _ hv => anyAtom_bbr_of_nb (EmbOk.noBorrow hv)) t h)

/-- A frame's values and types clean at the counter `n` (what `StClean` asks of each frame of `env.erase`). -/
def FrClean (n : Nat) (fr : Frame) : Prop :=
  (∀ v ∈ fr.temps.toList, ValClean n v ∧ v.borrowBelowRoot = false) ∧
    ∀ b ∈ fr.binds.toList, (ValClean n b.val ∧ b.val.borrowBelowRoot = false) ∧ (∀ T, b.ty = some T → TyClean n T) ∧
      ∀ P ws j, b.lazyTy = some (P, ws, j) → TyClean n P ∧ ∀ w ∈ ws, ValClean n w ∧ w.borrowBelowRoot = false

/-- A clean state with its environment replaced by one whose every frame is an old one or a clean one is clean. -/
theorem StClean.of_env {st : MState} {E : Env} (h : StClean st)
    (hE : ∀ fr ∈ E.toList, fr ∈ st.env.toList ∨ FrClean st.absTy.size fr) : StClean { st with env := E } := by
  refine ⟨fun fr hfr => ?_, h.2⟩
  simp only [Env.erase, Array.toList_map, List.mem_map] at hfr
  obtain ⟨fr₀, h₀, rfl⟩ := hfr
  rcases hE fr₀ h₀ with h₁ | h₁
  · exact h.1 _ (by simp only [Env.erase, Array.toList_map, List.mem_map]; exact ⟨fr₀, h₁, rfl⟩)
  · exact h₁

/-- A member of a list modified at one index is an old member or the modified one. -/
theorem mem_modify_cases {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α} (h : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  split
  · right; exact ⟨_, List.getElem_mem _, rfl⟩
  · left; exact List.getElem_mem _

/-- The frames of a clean state are clean. -/
theorem StClean.frame {st : MState} (h : StClean st) {fr : Frame} (hfr : fr ∈ st.env.toList) :
    FrClean st.absTy.size fr :=
  h.1 (Frame.erase fr) (by simp only [Env.erase, Array.toList_map, List.mem_map]; exact ⟨fr, hfr, rfl⟩)

/-- `s` grew from the anchor `A` (the tables, and the number of typed unknowns), and both are clean. -/
structure OnAnchorC (A s : MState) : Prop where
  grows : TablesGrow A s
  le : A.absTy.size ≤ s.absTy.size
  anchorClean : StClean A
  clean : StClean s
  /-- The erased flag is the anchor's (mc2, the plan's step (a); docs/31 D328's choice): every function of the block ends
  at the flag it started from (`withErased`, `withRuntime` restore it; a private copy's exit restores the saved state's),
  so a value-returning function's second clause can read the flag of its start at its end. -/
  erased : s.erasedDepth = A.erasedDepth

/-- **`x` keeps cleanliness, anchored at `A`**: every successful run from a clean state grown from `A` ends in one, and its
result and end state meet `post`. -/
def CleanIn (A : MState) {α : Type} (x : M α) (post : α → MState → Prop := fun _ _ => True) : Prop :=
  ∀ s b a s', OnAnchorC A s → Runs x s b a s' → OnAnchorC A s' ∧ post a s'

/-- **A continuation keeps cleanliness** (docs/31 D310's form, the orchestrator's ruling): at a value clean and a type
clean at the anchor's counter, every run of `k v T` keeps cleanliness. The leaf's type `T` is asked clean: `fixCont`'s
conversion types fresh unknowns from it (D310 (c) 2). -/
def KeepsClean (k : Value → Value → M Unit) : Prop :=
  ∀ (v T : Value) (A : MState), ValClean A.absTy.size v → v.borrowBelowRoot = false → TyClean A.absTy.size T →
    CleanIn A (k v T)

/-- **A continuation keeps cleanliness from anchors grown from `B`** (mc13: at a value with Ω's root clause, which every
evaluation's value carries: the continuation pushes or binds it) (lead55, docs/31 D314, the orchestrator's ruling): as
`KeepsClean`, at every anchor whose counter is at least `B`'s. `KeepsClean` quantified over EVERY anchor is FALSE at
`checkFix`'s continuation for a function whose calls are erased: it restores the body's start environment, which names the
start's unknowns, clean only at anchors whose counter covers them (`KeepsCleanAttack`). Consumed only at states grown from
the check's start, so the relative form is what is used; `KeepsClean` gives it at every `B` (`KeepsClean.from`). -/
def KeepsCleanFrom (B : MState) (k : Value → Value → M Unit) : Prop :=
  ∀ (v T : Value) (A : MState), B.absTy.size ≤ A.absTy.size → ValClean A.absTy.size v → v.borrowBelowRoot = false →
    TyClean A.absTy.size T → CleanIn A (k v T)

theorem KeepsClean.from {k : Value → Value → M Unit} (h : KeepsClean k) (B : MState) : KeepsCleanFrom B k :=
  fun v T A _ hv hvr hT => h v T A hv hvr hT

/-- From a later base (a counter at least as large). -/
theorem KeepsCleanFrom.mono {B B' : MState} {k : Value → Value → M Unit} (h : KeepsCleanFrom B k)
    (hn : B.absTy.size ≤ B'.absTy.size) : KeepsCleanFrom B' k :=
  fun v T A hA hv hvr hT => h v T A (Nat.le_trans hn hA) hv hvr hT

theorem ValClean.mono' {n n' : Nat} {v : Value} (h : ValClean n v) (hn : n ≤ n') : ValClean n' v :=
  ⟨fun σ hσ => Nat.lt_of_lt_of_le (h.1 σ hσ) hn, h.2⟩

theorem TyClean.mono' {n n' : Nat} {v : Value} (h : TyClean n v) (hn : n ≤ n') : TyClean n' v :=
  ⟨h.1.mono' hn, h.2⟩

/-- **A side of an equation, or a value compared** (mc13, design (α)): clean, no loan or mark, and no borrow BELOW ITS
ROOT, what an evaluation returns. A clean TYPE is one (`TyClean.side`); a side may be a borrow at its root, which
`mkEqM`'s D177 walk refuses, so it is not asked to be a clean TYPE. -/
def SideClean (n : Nat) (v : Value) : Prop := ValClean n v ∧ (∀ l, v.hasLoan l = false) ∧ v.borrowBelowRoot = false

theorem TyClean.side {n : Nat} {v : Value} (h : TyClean n v) : SideClean n v := ⟨h.1, h.2.1, bbr_of_noBorrow h.2.2⟩

theorem TyClean.bbr {n : Nat} {v : Value} (h : TyClean n v) : v.borrowBelowRoot = false := bbr_of_noBorrow h.2.2

theorem SideClean.mono {n n' : Nat} {v : Value} (h : SideClean n v) (hn : n ≤ n') : SideClean n' v :=
  ⟨h.1.mono' hn, h.2⟩

theorem HintClean.mono {n n' : Nat} {h : Option Value} (hc : HintClean n h) (hn : n ≤ n') : HintClean n' h := by
  rcases hc with hc | ⟨P, ws, e, hP, hw⟩
  · exact Or.inl (hc.mono hn)
  · exact Or.inr ⟨P, ws, e, hP.mono' hn, fun w h => ⟨(hw w h).1.mono' hn, (hw w h).2⟩⟩

/-- A frame clean at a counter is clean at every larger one. -/
theorem FrClean.mono {n n' : Nat} {fr : Frame} (h : FrClean n fr) (hn : n ≤ n') : FrClean n' fr :=
  ⟨fun v hv => ⟨(h.1 v hv).1.mono' hn, (h.1 v hv).2⟩, fun b hb =>
    let ⟨h1, h2, h3⟩ := h.2 b hb
    ⟨⟨h1.1.mono' hn, h1.2⟩, fun T e => (h2 T e).mono' hn, fun P ws j e =>
      let ⟨hP, hws⟩ := h3 P ws j e; ⟨hP.mono' hn, fun w hw => ⟨(hws w hw).1.mono' hn, (hws w hw).2⟩⟩⟩⟩

/-- **Restoring an earlier clean state's environment keeps a clean state clean** (PROVED; lead55, docs/31 D314; what
`popBody`'s field asks of an erased body's start environment): the environment of `B`, clean at `B`'s counter, put into a
clean `A` whose counter is at least `B`'s. -/
theorem StClean.withEnv {A B : MState} (hA : StClean A) (hB : StClean B) (hn : B.absTy.size ≤ A.absTy.size) :
    StClean { A with env := B.env } :=
  ⟨fun fr hfr => FrClean.mono (hB.1 fr hfr) hn, hA.2⟩

end Ochr.Meaning.Steps.Form.Master
