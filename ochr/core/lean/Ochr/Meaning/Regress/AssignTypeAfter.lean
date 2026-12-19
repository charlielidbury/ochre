import Ochr.Meaning.Steps.MasterAssign

/-!
# The write tests the value at the place's type AFTER the write (lead84's finding, RULING-84-1; docs/31 D425)

Until RULING-84-1 the reference's `.assign` clause tested the value written against `placeTy` read BEFORE the write, off
the OLD content. At a dependent tree field that is the old content's own type (`DataModel.readTy`'s by-content cases),
so the reference failed where the checker's strong update (D64, D110: an open field takes a storable value and is typed
by what it holds until it is repacked) succeeds, at the accepted

  `def OtherTree : Nat := (let c = MkV(S(Z), O); match c { MkV(n, x) => (x := TA; 0), })`

(`StrongUpdate`, `DependentFields.lean`: `inductive V := MkV(n : Nat, x : Fin1(n))`, `Fin1(S _) = One`,
`inductive Two := TA | TB`): `x` holds `O : One`, and `TA : Two` is no member of `One`. The clause now reads the type after
the write, at every path: a root's stored type and `*`'s content type are as before it
(`Strict.placeTy_assignAt_rootDeref`), a field's is `readTy` at the NEW content (`stepField_set`).

The pins, both directions:
* the clause reads the type after the write (`assign_clause`, by unfolding: it breaks if the test goes back before
  `assignAt`);
* `OtherTree`, at every data model whose shape for the field is `One`'s tree, the field DEPENDENT (`x : Fin1(n)`; lead111:
  only a dependent field is read by its content): the type before the write has no `TA`
  (`otherTree_before`: the old test failed), the type after it does (`otherTree_after`: the new test passes);
* a write that must still FAIL, `ParkNumber`'s shape (`x := 5` into the tree field `x : Fin1(n)`): a number is no
  constructor value, so the type after the write is the shape's own tree type at the current earlier fields, which has no
  number (`parkNumber_after`): the AFTER-WRITE TYPE TEST stops it, at every typed future;
* `LentIndexLie`'s shape (`x := 4` into the leaf `x : NV(b)` while `b` is lent; `NV(B0) = Nat`, `NV(B1) = Void`): a leaf's
  type after the write is its shape's at the current earlier fields, whatever is written (`readTy_of_not_dat`). The test
  reads one typed future (each live label its recorded member): where `b`'s records `B0` it passes (`4 : Nat`), so it is
  `lentOk` (`StateOk` at EVERY typed future, `b ↦ B1` among them, where the leaf's type is `Void`) that stops it there;
  where the record is `B1` the after-write test stops it already.
-/

namespace Ochr.Meaning.Regress.AssignTypeAfter

open Ochr Ochr.Meaning Ochr.Meaning.Steps.Form.Master

open Classical in
/-- **The clause reads the place's type AFTER the write** (the pin on the definition: by unfolding). -/
theorem assign_clause (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (p : Place) (u : Term)
    (s : SState) (hfl : K.D.flags (scopeOf s) (.assign p u) = (false, false)) :
    runT K ρ φ tl hint (.assign p u) s = (do
      let ((v, R), s) ← runT K ρ φ false (asgHintM K φ p u s) u s
      if R.label = none ∨ p.steps.2 = [] then
        match SM.guarded (AssignOk K φ p) (assignAt K φ p v R.label) s with
        | some (r, s₁) =>
          if ReadGood K.dm.read (placeTy K φ p s₁).m v ∧ labTyOk s R.label (placeTy K φ p s₁).m then
          let s₂ := invalidate K φ p s₁
          if InvalidateOk K φ p s₁ ∧ lentOk K φ p s₂ then some (r, s₂) else none
          else none
        | none => none
      else none) := by
  rw [Steps.Form.runT_assign _ _ _ _ s hfl]; rfl

section
variable (dm : DataModel) (Γ : List IndDecl)

/-- `One` and `Two` (`StrongUpdate`'s declarations), and their constructor values at a record. -/
def dOne : IndDecl := { name := "One", ctors := [("O", [])] }
def dTwo : IndDecl := { name := "Two", ctors := [("TA", []), ("TB", [])] }
def semO (r : Rec) : Sem := .dat dOne r 0 []
def semTA (r : Rec) : Sem := .dat dTwo r 0 []

/-- A member of a data type is a constructor value of its declaration at its record. -/
theorem dat_of_mem {D : IndDecl} {R : Rec} {w : Sem} (hw : w ∈ₛ[dm.read] dm.rawTy D R) :
    ∃ c fs, w = .dat D R c fs := by
  obtain ⟨a, ha⟩ := hw
  have hm : dm.Mem D R w := (dm.mem_iff_meanC D R w).2 ⟨a, (dm.read_car a).symm.trans ha⟩
  obtain ⟨c, fs, rfl, -⟩ := (DataLib.mem_iff dm.sig D R _).1 hm
  exact ⟨c, fs, rfl⟩

/-- `TA` is a member of `Two` at its record, in every data model (a constructor with no fields). -/
theorem semTA_mem (r : Rec) : semTA r ∈ₛ[dm.read] dm.rawTy dTwo r := by
  have hm : dm.Mem dTwo r (semTA r) :=
    (DataLib.mem_iff dm.sig dTwo r _).2 ⟨⟨0, by decide⟩, [], rfl, rfl⟩
  obtain ⟨x, hx⟩ := (dm.mem_iff_meanC dTwo r _).1 hm
  exact ⟨x, (dm.read_car x).trans hx⟩

/-- **`OtherTree`, before the write** (the old test): where the field's shape is `One`'s tree, the read gives the old
content `O` the type `One` at its own record, and `TA` is no member of it. -/
theorem otherTree_before {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {r₁ rO rT : Rec}
    (hdep : d.fieldDependent c i = true)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub dOne r₁) :
    dm.readTy Γ d r c i earlier (semO rO) = some (dm.rawTy dOne rO) ∧ ¬ (semTA rT ∈ₛ[dm.read] dm.rawTy dOne rO) := by
  refine ⟨by rw [semO, readTy_tree_dat dm Γ hdep hsh]; exact if_pos rfl, fun h => ?_⟩
  obtain ⟨_, _, he⟩ := dat_of_mem dm h
  exact absurd (congrArg IndDecl.name (Sem.dat.inj he).1) (by decide)

/-- **`OtherTree`, after the write** (the new test): the read gives `TA` its own type (`Two`, found by name), of which it
is a member. -/
theorem otherTree_after {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {r₁ rT : Rec}
    (hdep : d.fieldDependent c i = true)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub dOne r₁)
    (hΓ : Γ.find? (·.name == "Two") = some dTwo) :
    dm.readTy Γ d r c i earlier (semTA rT) = some (dm.rawTy dTwo rT) ∧ semTA rT ∈ₛ[dm.read] dm.rawTy dTwo rT := by
  refine ⟨?_, semTA_mem dm rT⟩
  rw [semTA, readTy_tree_dat dm Γ hdep hsh, if_neg (fun h => absurd (congrArg IndDecl.name h) (by decide))]
  unfold DataModel.ownTy; rw [show dTwo.name = "Two" from rfl, hΓ]; rfl

/-- **`ParkNumber`, after the write** (a write that must still fail): a number written into a tree-shaped field is read
at the shape's own tree type at the current earlier fields, which has no number. -/
theorem parkNumber_after {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec} (k : Nat)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) :
    dm.readTy Γ d r c i earlier (.el0 Nat k) = some (dm.rawTy d' r₀) ∧
      ¬ (Sem.el0 Nat k ∈ₛ[dm.read] dm.rawTy d' r₀) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [readTy_of_not_dat dm Γ (fun _ _ _ _ _ _ _ e => by cases e), hsh]; rfl
  · obtain ⟨_, _, e⟩ := dat_of_mem dm h; cases e

end

end Ochr.Meaning.Regress.AssignTypeAfter
