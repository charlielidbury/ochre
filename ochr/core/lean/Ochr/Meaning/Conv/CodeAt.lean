import Ochr.Meaning.Conv.ConvAt
import Ochr.Meaning.AssignCongr

/-!
# N3 for values that hold code, inside the induction (conv3, 2026-12-01; the brief's task 4)

`Hyps.CodeOk` (stated outside the induction, at every premise set, from no hypothesis) is replaced by N3 at EVERY
pair of values of the class `Q` the checker holds, in `ConvAt`'s form, proved by ONE induction on fuel
(`convAt_merged`) from the induction hypothesis and one named fact per clause of the paper's argument (docs/18
`<sec-n3>`, CV1 to CV6):

| clause | Lean | status |
|---|---|---|
| CV1 [Conv-refl] on code (`==` ignores binder names, and the parameters an embedded constructor value records) | `ReflQ` | reduces to two facts (below): UNPROVED |
| CV2 data | the walk's constructor cases | PROVED (`Ctor.alike_ind`, `Sound.alike_*`, at every value, code inside included) |
| CV3 sealed programs equal but for alike embedded values | `SealedQ` | reduces to `RunCongr` + principle 7: UNPROVED |
| CV3 at Π-closures (the fast path: same code, alike captures, same readings) | `PiCongQ` | same as CV3: UNPROVED |
| CV4 closures by the fast path | `ReflQ` | as CV1 |
| CV5 [Conv-fun] at two globals | `premFnFO_of` | DERIVED from the induction hypothesis (task 1's 6 facts) and `ObsQG` |
| CV5 [Conv-fun] at a closure | `PremFnCloAt` | reduces to the closure's call step (`StepCall`'s closure case, not built): UNPROVED |
| CV6 [Conv-pi] | `PremPiAt` | reduces to (II) for `evalType` at the generic state + D210's transfer: UNPROVED |
| unit laws on code | `UnitOk Q` | read true (`unitTop` touches only `And(True, ·)` heads; a sealed proposition's meaning does not read its hint) |

**The orchestrator's (v): ONE statement, one induction.** `ConvAt K φ N (QPair Q)` at every `N`, from `IH K φ N` and
itself below `N`. The first-order statement needed N3 at code as a separate hypothesis only because first-order
values are not closed under the observations of generic calls (a global may return a closure); the class of values
the checker holds is (`ObsQG`, checker), so at that class the two halves are one induction. No clause needs N3 at
the SAME fuel: the derivation's sub-derivations (embedded values, captures, fields) are handled by the walk, a
structural induction on the derivation, and the function rules' premises by the hypothesis below `N`.

**The orchestrator's RULING-C3-T3 note 1: stale values, the assignment at the end.** The two values are compared
from the comparison's start; the comparison ends with names only (`NamesKept`), and a generic run inside it may
refine an unknown IN PLACE in the state while a value held outside the state (the second closure, task 3 (I)) keeps
its old text. The claim is made at the start's assignment and carried to every assignment that agrees with it on the
unknowns the two values name, in particular the end's (`ConvAt.atEnd`), by the meaning's congruence under an
extension agreeing on the unknowns a value names: `AssignCongr.meanV_congrA` (PROVED). Inside [Conv-fun] the same
lemma carries the first side's observation across the second side's run (part of `ObsExtG`).
-/

namespace Ochr.Meaning.Conv
open Ochr Ochr.Meaning Ochr.Meaning.Strict Ochr.Meaning.Steps Ochr.Meaning.Steps.Form
open Ochr.Meaning.Steps.Form.Master

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

mutual
/-- **Two terms alike**: the same text but for alike embedded values (`ConvT` with `Alike` for `≡`). -/
inductive AlikeT : Term → Term → Prop
  | refl {t u : Term} : (t == u) = true → AlikeT t u
  | val {v w : Value} : Alike K ρ φ v w → AlikeT (.val v) (.val w)
  | letIn {h h' : Hint} {a b c d : Term} : AlikeT a c → AlikeT b d → AlikeT (.letIn h a b) (.letIn h' c d)
  | seq {a b c d : Term} : AlikeT a c → AlikeT b d → AlikeT (.seq a b) (.seq c d)
  | cong {a b c d : Term} : AlikeT a c → AlikeT b d → AlikeT (.cong a b) (.cong c d)
  | ascribe {a b c d : Term} : AlikeT a c → AlikeT b d → AlikeT (.ascribe a b) (.ascribe c d)
  | assign {p q : Place} {a b : Term} : (p == q) = true → AlikeT a b → AlikeT (.assign p a) (.assign q b)
  | matchNat {p q : Place} {z s z' s' : Term} : (p == q) = true → AlikeT z z' → AlikeT s s' →
      AlikeT (.matchNat p z s) (.matchNat q z' s')
  | call {f g : Term} {as bs : List Term} {h : Bool} : AlikeT f g → AlikeTL as bs → AlikeT (.call f as h) (.call g bs h)
  | succ {a b : Term} : AlikeT a b → AlikeT (.succ a) (.succ b)
  | ref {a b : Term} : AlikeT a b → AlikeT (.ref a) (.ref b)
  | eq {a b c d e f : Term} : AlikeT a d → AlikeT b e → AlikeT c f → AlikeT (.eq a b c) (.eq d e f)
  | id {a b c d e f : Term} : AlikeT a d → AlikeT b e → AlikeT c f → AlikeT (.id a b c) (.id d e f)
  | pi {hs hs' : List Hint} {ds ds' : List Term} {c c' : Term} : AlikeTL ds ds' → AlikeT c c' →
      AlikeT (.pi hs ds c) (.pi hs' ds' c')
  | fix {s s' : Hint} {hs hs' : List Hint} {ds ds' : List Term} {c c' b b' : Term} {d : Option Nat} :
      AlikeTL ds ds' → AlikeT c c' → AlikeT b b' → AlikeT (.fix s hs ds c d b) (.fix s' hs' ds' c' d b')
  | prim {n : String} {as bs : List Term} : AlikeTL as bs → AlikeT (.prim n as) (.prim n bs)
  | ctor {t : String} {c : Nat} {h h' : Hint} {ps qs as bs : List Term} : AlikeTL ps qs → AlikeTL as bs →
      AlikeT (.ctor t c h ps as) (.ctor t c h' qs bs)
  | tind {n : String} {as bs : List Term} : AlikeTL as bs → AlikeT (.tind n as) (.tind n bs)
  | matchInd {p q : Place} {t : String} {as bs : List (Hint × Term)} : (p == q) = true →
      AlikeTL (as.map (·.2)) (bs.map (·.2)) → AlikeT (.matchInd p t as) (.matchInd q t bs)

inductive AlikeTL : List Term → List Term → Prop
  | nil : AlikeTL [] []
  | cons {a b : Term} {as bs : List Term} : AlikeT a b → AlikeTL as bs → AlikeTL (a :: as) (b :: bs)
end

/-- **CV1, CV4** (`==` on values of the class: binder names ignored, and the parameters an embedded constructor value
records). Reduces to: the reference run never reads a binder's name (MODEL; terms are de Bruijn) and, at the class,
an embedded constructor value records parameters its position's type determines (CHECKER; D105; conv2's reading). -/
def ReflQ (Q : Value → Prop) : Prop := ∀ v w, Q v → Q w → (v == w) = true → Alike K ρ φ v w

/-- **CV3** (sealed programs equal but for alike embedded values). Reduces to `RunCongr` (MODEL: a text's strict run is
a function of its embedded values' meanings and readings; NOT the future congruence `RunCongr.lean` proves) and
principle 7 (CHECKER: every sealed program of the class has [Close]'s shape, which reads a reading at three points,
each equal on alike values). -/
def SealedQ (Q : Value → Prop) : Prop :=
  ∀ t u, Q (.sealed t) → Q (.sealed u) → AlikeT K ρ φ t u → Alike K ρ φ (.sealed t) (.sealed u)

/-- **CV3 at Π-closures** (the fast path: alike captures, the same readings, alike code). As `SealedQ`. -/
def PiCongQ (Q : Value → Prop) : Prop :=
  ∀ cs ds t u r r', Q (.tPi cs t r) → Q (.tPi ds u r') → RdEq Syn.machine r r' → AlikeL K ρ φ cs ds →
    AlikeT K ρ φ t u → Alike K ρ φ (.tPi cs t r) (.tPi ds u r')

/-- **CV6** at a premise set: [Conv-pi]'s premise sound at the class. -/
def PremPiQ (Q : Value → Prop) (G : Premises) : Prop := ∀ P P', Q P → Q P' → G.pi P P' → Alike K ρ φ P P'

/-- **CV5** at a premise set: [Conv-fun]'s premise sound at the class, the captures already alike. -/
def PremFnQ (Q : Value → Prop) (G : Premises) : Prop :=
  ∀ f g, Q f → Q g → isFnV f = true → isFnV g = true → AlikeL K ρ φ (capsOf f) (capsOf g) → G.fn f g →
    Alike K ρ φ f g
end

/-- **The class of values the checker holds**, with what the walk needs of it: closed under the parts conversion
compares (`Closed`), and under a sealed program's and a Π-closure's embedded values and a function's captures. -/
structure CodeClass (Q : Value → Prop) : Prop where
  base : Closed Q
  sealedVals : ∀ {t}, Q (.sealed t) → t.valsOk Q
  piCaps : ∀ {cs t r}, Q (.tPi cs t r) → ∀ a ∈ cs, Q a
  piVals : ∀ {cs t r}, Q (.tPi cs t r) → t.valsOk Q
  caps : ∀ {f}, Q f → ∀ a ∈ capsOf f, Q a

theorem valsOkArms_map {P : Value → Prop} : ∀ {as : List (Hint × Term)}, Term.valsOkArms P as →
    Term.valsOkList P (as.map (·.2))
  | [], _ => trivial
  | (_, t) :: as, h => ⟨h.1, valsOkArms_map h.2⟩

/-! ## The walk: N3 at every value of the class, from the clauses -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future} {G : Premises} {gs : List GDef} {Q : Value → Prop}

mutual
/-- **N3 at the class, on a derivation** (conv3): a derivation of `v ≡ w` in the machine's instance, both of the class,
makes them alike, from the clauses. CV2 (data) needs nothing: `Sound.alike_*`, `Ctor.alike_ind` hold at any values. -/
theorem convV_alike_Q (hQ : CodeClass Q) (hr : ReflQ K ρ φ Q) (hu : UnitOk K ρ φ Q) (hs : SealedQ K ρ φ Q)
    (hpc : PiCongQ K ρ φ Q) (hpi : PremPiQ K ρ φ Q G) (hfn : PremFnQ K ρ φ Q G) :
    ∀ {v w : Value}, ConvV Syn.machine G gs v w → Q v → Q w → Alike K ρ φ v w
  | _, _, .refl h, pv, pw => hr _ _ pv pw h
  | _, _, .unit _ _ d, pv, pw =>
    alike_of_unitTop_Q hu pv pw (convH_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.unit pv) (hQ.base.unit pw))

theorem convH_alike_Q (hQ : CodeClass Q) (hr : ReflQ K ρ φ Q) (hu : UnitOk K ρ φ Q) (hs : SealedQ K ρ φ Q)
    (hpc : PiCongQ K ρ φ Q) (hpi : PremPiQ K ρ φ Q G) (hfn : PremFnQ K ρ φ Q G) :
    ∀ {v w : Value}, ConvH Syn.machine G gs v w → Q v → Q w → Alike K ρ φ v w
  | _, _, .refl h, pv, pw => hr _ _ pv pw h
  | _, _, .succ d, pv, pw => alike_succ (convV_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.succ pv) (hQ.base.succ pw))
  | _, _, .tRef d, pv, pw => alike_tRef (convV_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.tRef pv) (hQ.base.tRef pw))
  | _, _, .tInd d, pv, pw => alike_tInd (convL_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.tInd pv) (hQ.base.tInd pw))
  | _, _, .tEq d1 d2 d3, pv, pw =>
    alike_tEq (convV_alike_Q hQ hr hu hs hpc hpi hfn d1 (hQ.base.tEq pv).1 (hQ.base.tEq pw).1)
      (convV_alike_Q hQ hr hu hs hpc hpi hfn d2 (hQ.base.tEq pv).2.1 (hQ.base.tEq pw).2.1)
      (convV_alike_Q hQ hr hu hs hpc hpi hfn d3 (hQ.base.tEq pv).2.2 (hQ.base.tEq pw).2.2)
  | _, _, .borrow d, pv, pw =>
    alike_borrow (convV_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.borrow pv) (hQ.base.borrow pw))
  | _, _, .ind _ d, pv, pw => alike_ind (convL_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.base.ind pv) (hQ.base.ind pw))
  | _, _, .sealed d, pv, pw =>
    hs _ _ pv pw (convT_alike_Q hQ hr hu hs hpc hpi hfn d (hQ.sealedVals pv) (hQ.sealedVals pw))
  | _, _, .piCong hrd dl dt, pv, pw =>
    hpc _ _ _ _ _ _ pv pw hrd (convL_alike_Q hQ hr hu hs hpc hpi hfn dl (hQ.piCaps pv) (hQ.piCaps pw))
      (convT_alike_Q hQ hr hu hs hpc hpi hfn dt (hQ.piVals pv) (hQ.piVals pw))
  | _, _, .pi h, pv, pw => hpi _ _ pv pw h
  | _, _, .fn hf hg _ _ _ dc h, pv, pw =>
    hfn _ _ pv pw hf hg (convL_alike_Q hQ hr hu hs hpc hpi hfn dc (hQ.caps pv) (hQ.caps pw)) h

theorem convL_alike_Q (hQ : CodeClass Q) (hr : ReflQ K ρ φ Q) (hu : UnitOk K ρ φ Q) (hs : SealedQ K ρ φ Q)
    (hpc : PiCongQ K ρ φ Q) (hpi : PremPiQ K ρ φ Q G) (hfn : PremFnQ K ρ φ Q G) :
    ∀ {as bs : List Value}, ConvL Syn.machine G gs as bs → (∀ a ∈ as, Q a) → (∀ b ∈ bs, Q b) →
      AlikeL K ρ φ as bs
  | _, _, .nil, _, _ => trivial
  | _, _, .cons d ds, pa, pb =>
    ⟨convV_alike_Q hQ hr hu hs hpc hpi hfn d (pa _ (List.mem_cons_self ..)) (pb _ (List.mem_cons_self ..)),
      convL_alike_Q hQ hr hu hs hpc hpi hfn ds (fun a h => pa a (List.mem_cons_of_mem _ h))
        (fun b h => pb b (List.mem_cons_of_mem _ h))⟩

theorem convT_alike_Q (hQ : CodeClass Q) (hr : ReflQ K ρ φ Q) (hu : UnitOk K ρ φ Q) (hs : SealedQ K ρ φ Q)
    (hpc : PiCongQ K ρ φ Q) (hpi : PremPiQ K ρ φ Q G) (hfn : PremFnQ K ρ φ Q G) :
    ∀ {t u : Term}, ConvT Syn.machine G gs t u → t.valsOk Q → u.valsOk Q → AlikeT K ρ φ t u
  | _, _, .refl h, _, _ => .refl h
  | _, _, .val d, pv, pw => .val (convV_alike_Q hQ hr hu hs hpc hpi hfn d pv pw)
  | _, _, .letIn d1 d2, p, q =>
    .letIn (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .seq d1 d2, p, q =>
    .seq (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .cong d1 d2, p, q =>
    .cong (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .ascribe d1 d2, p, q =>
    .ascribe (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .assign e d, p, q => .assign e (convT_alike_Q hQ hr hu hs hpc hpi hfn d p q)
  | _, _, .matchNat e d1 d2, p, q =>
    .matchNat e (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .call d1 d2, p, q =>
    .call (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convTL_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2.1 q.2.1)
  | _, _, .succ d, p, q => .succ (convT_alike_Q hQ hr hu hs hpc hpi hfn d p q)
  | _, _, .ref d, p, q => .ref (convT_alike_Q hQ hr hu hs hpc hpi hfn d p q)
  | _, _, .eq d1 d2 d3, p, q =>
    .eq (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2.1 q.2.1)
      (convT_alike_Q hQ hr hu hs hpc hpi hfn d3 p.2.2 q.2.2)
  | _, _, .id d1 d2 d3, p, q =>
    .id (convT_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2.1 q.2.1)
      (convT_alike_Q hQ hr hu hs hpc hpi hfn d3 p.2.2 q.2.2)
  | _, _, .pi d1 d2, p, q =>
    .pi (convTL_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .fix d1 d2 d3, p, q =>
    .fix (convTL_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convT_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2.1 q.2.1)
      (convT_alike_Q hQ hr hu hs hpc hpi hfn d3 p.2.2 q.2.2)
  | _, _, .prim d, p, q => .prim (convTL_alike_Q hQ hr hu hs hpc hpi hfn d p q)
  | _, _, .ctor d1 d2, p, q =>
    .ctor (convTL_alike_Q hQ hr hu hs hpc hpi hfn d1 p.1 q.1) (convTL_alike_Q hQ hr hu hs hpc hpi hfn d2 p.2 q.2)
  | _, _, .tind d, p, q => .tind (convTL_alike_Q hQ hr hu hs hpc hpi hfn d p q)
  | _, _, .matchInd e d, p, q =>
    .matchInd e (convTL_alike_Q hQ hr hu hs hpc hpi hfn d (valsOkArms_map p) (valsOkArms_map q))

theorem convTL_alike_Q (hQ : CodeClass Q) (hr : ReflQ K ρ φ Q) (hu : UnitOk K ρ φ Q) (hs : SealedQ K ρ φ Q)
    (hpc : PiCongQ K ρ φ Q) (hpi : PremPiQ K ρ φ Q G) (hfn : PremFnQ K ρ φ Q G) :
    ∀ {ts us : List Term}, ConvTL Syn.machine G gs ts us → Term.valsOkList Q ts → Term.valsOkList Q us →
      AlikeTL K ρ φ ts us
  | _, _, .nil, _, _ => .nil
  | _, _, .cons d ds, p, q =>
    .cons (convT_alike_Q hQ hr hu hs hpc hpi hfn d p.1 q.1) (convTL_alike_Q hQ hr hu hs hpc hpi hfn ds p.2 q.2)
end

end

/-! ## The claim at the comparison's end (RULING-C3-T3 note 1) -/


mutual
/-- `NoProp` reads only the context's declarations. -/
theorem noProp_congr {K₁ K₂ : RunCtx} (hΓ : K₁.Γ = K₂.Γ) : ∀ (v : Value), NoProp K₁ v → NoProp K₂ v
  | .succ a, h => noProp_congr hΓ a h
  | .tEq A a b, h => ⟨noProp_congr hΓ A h.1, noProp_congr hΓ a h.2.1, noProp_congr hΓ b h.2.2⟩
  | .tInd _ args, h => noPropL_congr hΓ args h
  | .ind _ _ _ _ fs, h => ⟨fun d hd => h.1 d (hΓ ▸ hd), noPropL_congr hΓ fs h.2⟩
  | .tRef A, h => noProp_congr hΓ A h
  | .borrow _ w, h => noProp_congr hΓ w h
  | .gloan _ w, h => noProp_congr hΓ w h
  | .clo cs _ _, h => noPropL_congr hΓ cs h
  | .tPi cs _ _, h => noPropL_congr hΓ cs h
  | .zero, _ => trivial
  | .unit, _ => trivial
  | .gfn _, _ => trivial
  | .loan _, _ => trivial
  | .bot, _ => trivial
  | .abs _, _ => trivial
  | .sealed _, _ => trivial
  | .proof, _ => trivial
  | .tNat, _ => trivial
  | .tUnit, _ => trivial
  | .sort _, _ => trivial

theorem noPropL_congr {K₁ K₂ : RunCtx} (hΓ : K₁.Γ = K₂.Γ) : ∀ (vs : List Value), NoPropL K₁ vs → NoPropL K₂ vs
  | [], _ => trivial
  | v :: vs, h => ⟨noProp_congr hΓ v h.1, noPropL_congr hΓ vs h.2⟩
end

/-- **`Alike` across an extension** (PROVED from `AssignCongr.meanV_congrA`): two values naming only unknowns below
`n` are alike at every assignment and `Δ` agreeing below `n` with ones at which they are alike. This is what carries a
value held outside the state (a stale value: the second closure of task 3 (I)) across a refinement made in place by a
run in between, and the claim from the comparison's start to its end. -/
theorem Alike.congrA {K : RunCtx} {Δ Δ' : Nat → TyS} {ρ ρ' : Assignment} {φ : Future} {v w : Value} {n : Nat}
    (hv : ∀ σ, v.anyAtom (· == .abs σ) = true → σ < n) (hw : ∀ σ, w.anyAtom (· == .abs σ) = true → σ < n)
    (hag : ∀ σ, σ < n → ρ' σ = ρ σ ∧ Δ' σ = Δ σ)
    (h : Alike { K with Δ := Δ } ρ φ v w) : Alike { K with Δ := Δ' } ρ' φ v w := by
  intro hint T nv nw fv fw
  have ev := meanV_congrA { K with Δ := Δ } Δ' ρ ρ' φ v hint
    (fun σ hσ => ⟨(hag σ (hv σ hσ)).1.symm, (hag σ (hv σ hσ)).2.symm⟩)
  have ew := meanV_congrA { K with Δ := Δ } Δ' ρ ρ' φ w hint
    (fun σ hσ => ⟨(hag σ (hw σ hσ)).1.symm, (hag σ (hw σ hσ)).2.symm⟩)
  have e := h hint T (noProp_congr (K₁ := { K with Δ := Δ' }) (K₂ := { K with Δ := Δ }) rfl v nv)
    (noProp_congr (K₁ := { K with Δ := Δ' }) (K₂ := { K with Δ := Δ }) rfl w nw) (by rw [ev]; exact fv) (by rw [ew]; exact fw)
  rw [ev, ew] at e
  exact e

/-- **N3 at the comparison's end**: from `ConvAt`, two values naming only unknowns below the start's counter (clean at
the start) are alike at EVERY assignment agreeing with the start's below that counter, the one the comparison ends
with included (the comparison only adds names, `NamesKept`). -/
theorem ConvAt.atEnd {K : RunCtx} {φ : Future} {n : Nat} {P : Value → Value → Prop} (hc : ConvAt K φ n P)
    {Δ : Nat → TyS} {ρ : Assignment} {π : Nat → Nat} {m : Nat} {st st' : MState} {v w : Value} {bh : Nat}
    (hm : m ≤ n) (he : ConvEntry { K with Δ := Δ } ρ st st') (hq : P v w)
    (hv : ∀ σ, v.anyAtom (· == .abs σ) = true → σ < st.absTy.size)
    (hw : ∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size)
    (h : Runs (Ochr.conv m v w) st bh true st') :
    NamesKept st st' ∧ ∀ (Δ' : Nat → TyS) (ρ' : Assignment), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
      Alike { K with Δ := Δ' } ρ' (fun l => φ (π l)) v w := by
  obtain ⟨hk, hal⟩ := hc Δ ρ π m st st' v w bh hm he hq h
  exact ⟨hk, fun Δ' ρ' hag => Alike.congrA hv hw hag hal⟩

/-! ## ONE induction for every pair of the class -/

/-- Pairs of values of the class. -/
def QPair (Q : Value → Prop) (v w : Value) : Prop := Q v ∧ Q w

/-- **The model's code clauses at every assignment** (CV1, the unit laws, CV3 twice; MODEL + principle 7; UNPROVED). -/
def CodeModelAt (K : RunCtx) (φ : Future) (Q : Value → Prop) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat),
    ReflQ { K with Δ := Δ } ρ (fun l => φ (π l)) Q ∧ UnitOk { K with Δ := Δ } ρ (fun l => φ (π l)) Q ∧
      SealedQ { K with Δ := Δ } ρ (fun l => φ (π l)) Q ∧ PiCongQ { K with Δ := Δ } ρ (fun l => φ (π l)) Q

/-- **The observations of a generic call are of the class** (CHECKER; READ TRUE: a run of a value of the class makes
values of the class, principle 7; the first-order class is NOT closed under it, finding (v)). -/
def ObsQG (Q : Value → Prop) : Prop :=
  ∀ k a b st₁ (D : GenData), GenOk k a b st₁ D → QPair Q D.of D.og ∧ PairL (QPair Q) D.cellsf D.cellsg

/-- **CV6 inside the induction** (MIXED; UNPROVED): [Conv-pi]'s premise sound at a comparison at fuel `m ≤ N`, from the
induction hypothesis at `N` and N3 below `N`. Reduces to (II) for `evalType` at `convPi`'s generic state and D210's
transfer to the model's telescope (conv1's `PremPi`), with the domains' comparisons by N3 below `N`. -/
def PremPiAt (K : RunCtx) (φ : Future) (Q : Value → Prop) : Prop :=
  ∀ N, IH K φ N → (∀ k, k < N → ConvAt K φ k (QPair Q)) →
    ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (m : Nat) (st st' : MState), m ≤ N →
      ConvEntry { K with Δ := Δ } ρ st st' →
      PremPiQ { K with Δ := Δ } ρ (fun l => φ (π l)) Q (machPremisesRF NamesKept (· < m) st)

/-- **CV5 at a closure, inside the induction** (MIXED; UNPROVED): [Conv-fun]'s premise sound when a side is not a global.
Reduces as `premFnFO_of` does, with the closure's call step (`StepCall`'s closure case, not built: the body run in its
captures' frame, the `.fix` clause's meaning) for `CallFnG`, and the closure's captures alike (given). -/
def PremFnCloAt (K : RunCtx) (φ : Future) (Q : Value → Prop) : Prop :=
  ∀ N, IH K φ N → (∀ k, k < N → ConvAt K φ k (QPair Q)) →
    ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (m : Nat) (st st' : MState), m ≤ N →
      ConvEntry { K with Δ := Δ } ρ st st' →
      ∀ f g, Q f → Q g → isFnV f = true → isFnV g = true → ¬ (FO f ∧ FO g) →
        AlikeL { K with Δ := Δ } ρ (fun l => φ (π l)) (capsOf f) (capsOf g) →
        (machPremisesRF NamesKept (· < m) st).fn f g → Alike { K with Δ := Δ } ρ (fun l => φ (π l)) f g

/-- **N3 at every pair of the class, by ONE induction on fuel** (conv3; the brief's task 4 and RULING-C3-T1 (v)). DERIVED
from task 1's six facts for the generic call of globals (`CallFnG`, `GenRunG`, `GenPtG`, `ObsExtG`, `CurApartG`,
`NamesPreG`), the class (`CodeClass`), and the code clauses: `CodeModelAt` (CV1, unit laws, CV3), `PremPiAt` (CV6),
`PremFnCloAt` (CV5 at closures), `ObsQG`. Nothing about values without code is assumed separately: they are the
case where the code clauses are not reached. -/
theorem convAt_merged {K : RunCtx} {φ : Future} {Q : Value → Prop} (hF : CallFnG K φ) (hR : GenRunG)
    (hP : GenPtG K φ) (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) (hQ : CodeClass Q)
    (hM : CodeModelAt K φ Q) (hPi : PremPiAt K φ Q) (hClo : PremFnCloAt K φ Q) (hobs : ObsQG Q) :
    ∀ N, IH K φ N → ConvAt K φ N (QPair Q) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N IHN =>
    intro ih Δ ρ π m st st' v w bh hm he hq h
    have hc : ∀ k, k < N → ConvAt K φ k (QPair Q) := fun k hk => IHN k hk (ih.mono (Nat.le_of_lt hk))
    obtain ⟨d, hk⟩ := conv_refine_fuel m st st' v w bh h
    obtain ⟨hr, hu, hs, hpc⟩ := hM Δ ρ π
    have hfo := premFnFO_of (π := π) hF hR hP hO hC hN ih hc hobs hm he
    refine ⟨hk, convV_alike_Q hQ hr hu hs hpc (hPi N ih hc Δ ρ π m st st' hm he) ?_ d hq.1 hq.2⟩
    intro f g pf pg hf hg hcaps hG
    by_cases hfg : FO f ∧ FO g
    · exact hfo f g hfg.1 hfg.2 hf hg hG
    · exact hClo N ih hc Δ ρ π m st st' hm he f g pf pg hf hg hfg hcaps hG

/-- **Every fuel**: with the 32 steps (`master`), N3 at every pair of the class at every fuel. -/
theorem convAt_merged_all {K : RunCtx} {φ : Future} {Q : Value → Prop} (hs : ∀ u, AllSteps { K with uc := u } φ) (hF : CallFnG K φ)
    (hR : GenRunG) (hP : GenPtG K φ) (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) (hQ : CodeClass Q)
    (hM : CodeModelAt K φ Q) (hPi : PremPiAt K φ Q) (hClo : PremFnCloAt K φ Q) (hobs : ObsQG Q) :
    ∀ N, ConvAt K φ N (QPair Q) :=
  fun N => convAt_merged hF hR hP hO hC hN hQ hM hPi hClo hobs N (ih_all hs N)

end Ochr.Meaning.Conv
