import Ochr.Meaning.Steps.StepValKinds

/-!
# `SealedTypeAgreeG`: the type the checker reads off a sealed program's text is the type of the reference's run (lead143)

The checker types a sealed program BY ITS TEXT (`valType?` → `sealedType`, D182: the head's function type at the
text's arguments); the reference means it BY RUNNING THE TEXT from the empty state (`meanV`'s and `valT`'s `.sealed`
clauses). Nothing in the proof said the two agree. lead118's paper attack (its report, item 3) walked every shape of text
[Close] makes and found them agreeing, given what this file's fact takes; lead143 settled the link it left open.

THE FUNCTION UNDER CHECK (lead143, 19 December: FALSE without the exclusion). The checker types a call of the function
under check by its DECLARED codomain (a `by` function is in the globals during its own check, `Check.lean`, D147),
the reference by the stage closure's WEAKENED codomain (`MemBelow`, `weakCod`: the true codomain only at arguments of
rank below the bound, `Unit`/`True` above). Above the bound the reference's run SUCCEEDS (the stage closure answers
`fillVal` there, a member of `fillTy`), so `VOk`'s `SealedOk` holds and does not exclude it: at `K.cur = some (f, 0)`,
`⌈f(1)⌉` with `f : Π(n : Nat). Nat` is typed `Nat` by the checker and `Unit` by the reference. `RecTie` does not
exclude it either: it bounds the [Rec] stack's entries, not a sealed text's arguments. The fact therefore claims
nothing at a text naming the function under check (`CurFree`); there the agreement leans on "a sealed program calling
the function under check calls it below the bound", which [Rec]'s test (`recCheck`, run before `evalCall` closes the
call off) makes true at every reachable state, and which nothing carries yet (`OPEN.md` row 290).

THE DECISION TABLE: not taken (`ProgTable`): lead135 settled its freedom harmless for the type (`SM.erasedIf` gives
`prop True` only where the inner run returns `⋆`, whose own type is then a true proposition, the same by propext).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- **A sealed program's text names the function under check nowhere** (its head, its arguments, the cells' contents,
inside a sealed head's own text): no atom `.gfn n` where `K.cur` names `n`. Where no function is under check, every
text is. -/
def CurFree (K : RunCtx) (t : Term) : Prop :=
  ∀ n b, K.cur = some (n, b) → t.anyAtom (· == .gfn n) = false

/-- (STA) **`SealedTypeAgreeG`: the type the checker reads off a sealed program's text means the type of the
reference's run of it** (MIXED; lead143, 19 December; STATED): where the checker's `valType?` of `.sealed t` returns `S`
at `st` (the `Runs` premise `SealedTypedAt` has), the state meets `Pre` (the globals' types, `GlobalsOk.ty`), the
unknowns the text names are typed at `st` (`EmbTyped`: an unknown head's type `K.Δ σ` is the checker's), the sealed
program is SOUND (`Strict.VOk`: its run succeeds whole in its own type at every hint, `SealedOk`), and its text names no
function under check (`CurFree`; FALSE without it, see the module doc): at every hint, the meaning of `S` (read under the
constant future, `Value.tyS`) is the type of the reference's run of `t` (`valT`'s `.sealed` clause).
ARGUED by shape (lead118's report, item 3; the shape at the function under check excluded): (1) a result `L; f(ā)`:
the head's function type's codomain at the arguments, simulated by the codomain's evaluation, given agreement at the
head (a closure: `CloPiOk`; a global not under check: `GlobalsOk.ty`; an unknown: `EmbTyped`; a sealed head: by
induction on the text); (2) a borrow result: the content of that codomain; (3) a fill: the content of the domain at the
earlier arguments; (4) a stuck block's call: its codomain `.val B`, the checked arm's type conv `B` under the split's
refinement, which ρ satisfies; an unchecked block's codomain gives no type (`evalCore`, D183); (5) `⋄hint`: no type;
(6) a re-run text: the same shapes at new arguments. -/
def SealedTypeAgreeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (st st' : MState) (k b : Nat) (t : Term) (S : Value),
    Pre K ρ st → (Term.val (.sealed t)).EmbTyped K ρ st → Strict.VOk K ρ φ true (.sealed t) → CurFree K t →
    Runs (Ochr.valType? k (.sealed t)) st b (some S) st' →
    ∀ H : TyS, (Value.tyS K.dm K.M K.Γ ρ S).m = (valT K ρ φ H (.sealed t)).m

/-- The checker always types a sealed program (its text read, `sealedType`) or fails: `valType?` never answers "no
type" at one. -/
theorem valType?_sealed_ne_none {t : Term} {k b : Nat} {st st'' : MState}
    (h : Runs (Ochr.valType? k (.sealed t)) st b none st'') : False := by
  cases k with
  | zero => unfold Ochr.valType? at h; exact (runs_exhausted_iff.mp h).elim
  | succ k =>
    unfold Ochr.valType? at h
    have h' : Runs (Ochr.sealedType k t >>= fun T => pure (some T)) st b none st'' := h
    obtain ⟨T, st₁, b₁, -, h2⟩ := Runs.bind_inv h'
    exact absurd (runs_pure_inv h2).1 (by simp)

/-- **`ValAgreeG` at a sealed program whose text names no function under check** (DERIVED, lead143) from `ValInvG`
(CHECKER, swept: the type the checker returns is `valType?`'s, or the hint where `valType?` answers "no type", which it
never does at a sealed program, `valType?_sealed_ne_none`) and `SealedTypeAgreeG`. -/
theorem valAgree_sealed (hVI : ValInvG) (hSTA : SealedTypeAgreeG) {K : RunCtx} {ρ : Assignment} {φ : Future}
    {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat} {T : Value}
    {H : TyS} (hcf : CurFree K t) (hm : ModeR st) (hp : Pre K ρ st)
    (het : (Term.val (.sealed t)).EmbTyped K ρ st) (hvok : (Term.val (.sealed t)).valsOk (Strict.VOk K ρ φ true))
    (h : Runs (Ochr.eval n typed (.val (.sealed t)) hint given) st bh (.sealed t, some T) st') :
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H (.sealed t)).m := by
  obtain ⟨-, -, -, -, hform⟩ := hVI n typed _ hint given st st' bh _ (some T) hm h
  rcases hform with e | ⟨T', e, ⟨k, b, st'', hr⟩ | ⟨-, hw⟩⟩
  · cases e
  · cases e; exact hSTA K ρ φ st st'' k b t _ hp het hvok.1 hcf hr H
  · rcases hw with e | ⟨l, e⟩ | ⟨k, b, st'', hr⟩
    · cases e
    · cases e
    · exact (valType?_sealed_ne_none hr).elim

end Ochr.Meaning.Steps.Form.Master
