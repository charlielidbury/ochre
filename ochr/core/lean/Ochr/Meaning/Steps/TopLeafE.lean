import Ochr.Meaning.Steps.TopFixN
import Ochr.Meaning.Steps.TopLeaf

/-!
# The leaf of a function whose calls are ERASED, from the erased tail form (lead56; docs/31 D317)

At a function whose class returns proofs or types (`fnErasedD` of the codomain's reading), the reference runs the body as
a statement (`SM.bodyRun true`, main's D142, docs/31 D295): on a copy, the pop at the state the body STARTED from, the
result the run's, label-free. And where the table reads the body as a proof, `TailAt` concludes the ERASED form only
(`TailOutE`, docs/31 D248): the reference's run succeeds from the start's state, the checker's value means its result,
the leaf type means its result type, `Pre` at the leaf and the goal's meaning kept; NO relation at the leaf.

`fixNLeaf_of` (the data function's leaf) reads the relation at the leaf, for `LeafPopG` (the reference's ends after the
body). At an erased function the pop is the START's, and without a borrow parameter the start holds no live label
(`liveLabels_startU`): the ends are vacuous, and no fact about the pop is needed. So the erased leaf is derived from the
erased form, `LeafReturnG` and `LeafConvG` (both already quantified over every `start`, `some` included), the goal
clause, the start's hint and the fundamental lemma, at EVERY function without `by` whose calls are erased and which has
no borrow parameter, the body read as a proof or not (`fixNLeaf_ofE`).

Where "the type is true at the argument" comes from, at a lemma `L (n : Nat) : Eq(Nat, n, n) := refl`: the fundamental
lemma makes the reference's result a member of its result type (`GoodRes`: for a proof, `•` at `prop True`, the type
`SM.erasedIf` gives a proof that runs); `StrAgree` (the erased form) makes that type the meaning of the checker's leaf
type `T` (`⊤`); `LeafConvG` (the checker's `conv T g` at the leaf, N3) makes it the leaf goal's meaning; the goal clause
(the erased form) the start goal's; the start's hint (`FixNStartAt`) the codomain at the argument, `⟦Eq(Nat, a, a)⟧`.
So the reference's `•` is a member of `⟦Eq(Nat, a, a)⟧`: the conversion at the leaf carries the truth.
-/

namespace Ochr.Meaning.Steps.Form.Top.LeafE

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Form.Top.Leaf (LeafReturnG LeafConvG foldl_fixStep_cells)

/-- The closure's frame pushes no label for a parameter that is not a borrow: the shape is kept. -/
theorem foldl_fixStep_shape (fb : List PBind × PBind) :
    ∀ (l : List (Sem × PiDom)) (s : SState) (acc : List Sem) (cells : List Pos), (∀ p ∈ l, p.2.isRef = false) →
      (l.foldl (fixStep fb) (s, acc, cells)).1.shape = s.shape
  | [], _, _, _, _ => rfl
  | p :: l, s, acc, cells, h => by
    simp only [List.foldl_cons]
    have hp : p.2.isRef = false := h p (List.mem_cons_self ..)
    unfold fixStep
    simp only [hp, Bool.false_eq_true, if_false]
    exact foldl_fixStep_shape fb l _ _ cells fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A state with no label anywhere has no live label. -/
theorem liveLabels_of_shape {s : SState} (h : s.shape = fun _ => none) : s.liveLabels = [] := by
  have hn : ∀ l : List Pos, l.filterMap (fun _ => (none : Option Nat)) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  unfold SState.liveLabels
  rw [h, hn, List.mergeSort_nil]

/-- **The closure's start without a borrow parameter holds no live label** (`formG` has none, `under` and a plain
parameter's push add none). -/
theorem liveLabels_startU (K : RunCtx) (ρ : Assignment) (φ : Future) (ds : List Term) (c : Term) (a : List Sem)
    (hnoref : ∀ p ∈ psG K ρ φ ds, p.isRef = false) : (startU K ρ φ ds c a).liveLabels = [] := by
  apply liveLabels_of_shape
  unfold startU
  rw [foldl_fixStep_shape _ _ _ _ _ (fun p hp => hnoref p.2 (List.of_mem_zip hp).2)]
  funext p
  show p.down?.bind (fun _ => none) = none
  cases p.down? <;> rfl

section
variable {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl}

/-- **`FixNLeafAt` at every function without `by` whose calls are erased and which has no borrow parameter** (PROVED
from `TailAt`'s ERASED conclusion and two named leaf facts, `LeafReturnG` and `LeafConvG`; NOT `LeafPopG`). The
leaf's result is the body's run's (`heq`), good by the fundamental lemma (`hfund`); [Return] excludes `⊥`; its type is
the leaf type's meaning (`StrAgree`, the erased form), the leaf goal's (`LeafConvG`: `conv T g`, N3), the start goal's
(the goal clause, the erased form), the codomain at `a` (the start's hint). The body runs as a statement
(`SM.bodyRun true`): the pop is at the start, whose live labels are none (no borrow parameter), so its ends pass
vacuously; the result is label-free; no cell, so no final. -/
theorem fixNLeaf_ofE (hRet : LeafReturnG) (hConv : LeafConvG) (P : ProgState) (d : Def) (w : FixWit)
    (hside : ∀ ρ φ, fnErasedD (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).2.2 = true ∧
      (∀ p ∈ psG (P.ctx dm D Γ w.st₁) ρ φ d.doms, p.isRef = false) ∧
      (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).isRef = false ∧
      ∀ a, (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a ≠ TyM.err) :
    FixNLeafAt dm D Γ P d w := by
  intro ρ ρa Δa φ π a _ _ _ hhint hT heq hfund
  obtain ⟨her, hnoref, hdata, hcod⟩ := hside ρ φ
  obtain ⟨stl, v, T, ⟨bk, stk, hk⟩, ⟨ρ', Δ', π', r, s', -, hx, hmv, hstr, hpl, hgoal⟩, -⟩ := hT.2
  rw [heq] at hx
  obtain ⟨hgood, -⟩ := hfund r s' hx
  have hty : r.2.m = (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a := by
    rw [← hstr, hConv _ _ _ v T stl stk bk hk _ ρ' hpl, hgoal, hhint]
    rfl
  have hmem : r.1 ∈ₛ[dm.read] (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a := by
    rcases hgood with h | h | ⟨he, -⟩
    · rw [← hty]; exact h
    · exact absurd (hmv.trans h) (hRet _ _ _ v T stl stk bk hk _ ρ' _ r.2 hpl)
    · exact absurd (hty ▸ he) (hcod a)
  have hcells : ∀ s₀ : SState, ((a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)).foldl
      (fixStep (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)) (s₀, [], [])).2.2 = [] := fun s₀ =>
    foldl_fixStep_cells (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)
      (a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)) s₀ [] [] (fun p hp => hnoref p.2 (List.of_mem_zip hp).2)
  have hlive := liveLabels_startU (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod a hnoref
  unfold fixBodyU fixBodyWith
  dsimp only
  generalize hF : List.foldl (fixStep (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)) _
    (a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)) = F
  have hs₂ : startU (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod a = F.1 := by rw [← hF]; rfl
  have hc₂ : F.2.2 = [] := by rw [← hF]; exact hcells _
  obtain ⟨s₂, acc, cells⟩ := F
  simp only at hs₂ hc₂
  subst hc₂
  rw [her]     -- main's D142: an erased function's body is a statement, its pop at the start
  simp only [SM.bodyRun, SM.stmtIf, if_true]
  rw [← hs₂, hx]
  simp only [Option.map_some]
  rw [hlive]
  simp only [List.filter_nil]
  -- the start's ends: no live label, vacuous
  have hE : EndsOk (P.ctx dm D Γ w.st₁) φ [] (startU (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod a) := trivial
  simp only [hE, if_true]
  refine ⟨_, rfl, ⟨hmem, fun i p hi hr => ?_⟩, fun h => ?_, ?_⟩
  · rw [hnoref p (List.mem_of_getElem? hi)] at hr; cases hr
  · rw [hdata] at h; cases h
  · simp only [List.map_nil, List.length_nil]
    rw [eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp; simp [hnoref p hp]

end

end Ochr.Meaning.Steps.Form.Top.LeafE
