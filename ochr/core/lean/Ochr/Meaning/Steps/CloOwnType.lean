import Ochr.Meaning.Closure

/-!
# Does membership pin a closure's own type? (lead69, task 1; docs/31 D375)

The question (RULING-68-T1's follow-up): the reference binds and passes a value only at a type it is a MEMBER of, and
`SGood` keeps every binding good at its type; if membership of a closure in a function type pinned that type to the
closure's own, `CallPtV.headOwn` would follow from goodness, with no relation clause and no conversion soundness.

**It does not.** A function type's code encodes its elements by their CARRIER alone (`Code0.enc (.pi C t) f = .el0 C f`,
and so at levels 1 and 2): membership in a Π-type is equality of the two Lean CARRIER TYPES, nothing about the
telescope (`closureAt_mem_iff`, PROVED: at a data sort, a closure that is not `err` is a member of `piTyAt R l' ds' out'`
iff `l = l'` and the two telescopes' carriers are equal). Equal carriers do not give equal telescopes:
* PROVED (`clo_mem_other`): `Π(h : &E). Nat` and `Π(h : E). Nat` at an empty proposition `E` are DIFFERENT meanings
  (`piTy_ref_ne_val`: the first parameter's borrow flag differs) with EQUAL carriers (`carrier_ref_val`: functions out of
  the empty type, the codomain families equal by `funext`), so every closure of the first is a member of the second.
* At a non-empty domain, a pair is neither provable nor refutable in Lean: pinning the telescope from the carrier needs
  injectivity of Lean's Π-former (`((a : A) → B a) = ((a : A') → B' a) → A = A' ∧ B ≍ B'`) and of the data carriers
  `car d r` in `(d, r)`, neither of which Lean's logic proves. So no proof of `headOwn` can come from membership.
At sort `0` a closure is `⋆` (`closureAt_zero`), a member of every true Π-proposition, which pins nothing; there the
call is the token whatever the head's type (`callOf`'s `.prop` clause), so nothing is owed.
-/

namespace Ochr.Meaning

open Classical

/-- The two function types' telescope carriers at sort `l` are the same Lean type (`True` off the data sorts). -/
def CarrierEq (R : DataRead) (l : Nat) (ds : List PiDom) (out : PiCod) (ds' : List PiDom) (out' : PiCod) : Prop :=
  match l with
  | 1 => (telL (lvl0 R) ds [] PUnit out).1 = (telL (lvl0 R) ds' [] PUnit out').1
  | 2 => (telL (lvl1 R) ds [] PUnit out).1 = (telL (lvl1 R) ds' [] PUnit out').1
  | 3 => (telL (lvl2 R) ds [] PUnit out).1 = (telL (lvl2 R) ds' [] PUnit out').1
  | _ => True

/-- A closure at a level that is not `err` is the level's tag at its code's carrier. -/
theorem closureL_pack (L : Lvl) (φ : Future) {C : Type _} (t : Tel L.Code PUnit C) (g : List Sem → Option BodyOut)
    (h : closureL L φ t g ≠ .err) : ∃ F, closureL L φ t g = L.pack C F := by
  unfold closureL at h ⊢
  split
  · exact ⟨_, rfl⟩
  · rename_i hn; rw [hn] at h; exact absurd rfl h

/-- Membership of a level-0 element in a function type at any sort: exactly sort `1` at the same carrier. -/
theorem el0_mem_piTyAt (R : DataRead) (C : Type) (F : C) (l' : Nat) (ds' : List PiDom) (out' : PiCod) :
    (Sem.el0 C F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 1 ∧ (telL (lvl0 R) ds' [] PUnit out').1 = C := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 =>
    simp only [piTyAt, piTyL, Sem.mem, true_and]
    constructor
    · rintro ⟨a, ha⟩; exact (Sem.el0.inj ha).1
    · intro h; subst h; exact ⟨F, rfl⟩
  | 2 => simp [piTyAt, piTyL, TyM.of1, Sem.mem, Code1.enc]
  | 3 => simp [piTyAt, piTyL, TyM.of2, Sem.mem, Code2.enc]
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- Membership of a level-1 element in a function type at any sort: exactly sort `2` at the same carrier. -/
theorem el1_mem_piTyAt (R : DataRead) (C : Type 1) (F : C) (l' : Nat) (ds' : List PiDom) (out' : PiCod) :
    (Sem.el1 C F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 2 ∧ (telL (lvl1 R) ds' [] PUnit out').1 = C := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 => simp [piTyAt, piTyL, Sem.mem, Code0.enc]
  | 2 =>
    simp only [piTyAt, piTyL, TyM.of1, Sem.mem, true_and]
    constructor
    · rintro ⟨a, ha⟩; exact (Sem.el1.inj ha).1
    · intro h; subst h; exact ⟨F, rfl⟩
  | 3 => simp [piTyAt, piTyL, TyM.of2, Sem.mem, Code2.enc]
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- Membership of a level-2 element in a function type at any sort: exactly sort `3` at the same carrier. -/
theorem el2_mem_piTyAt (R : DataRead) (C : Type 2) (F : C) (l' : Nat) (ds' : List PiDom) (out' : PiCod) :
    (Sem.el2 C F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 3 ∧ (telL (lvl2 R) ds' [] PUnit out').1 = C := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 => simp [piTyAt, piTyL, Sem.mem, Code0.enc]
  | 2 => simp [piTyAt, piTyL, TyM.of1, Sem.mem, Code1.enc]
  | 3 =>
    simp only [piTyAt, piTyL, TyM.of2, Sem.mem, true_and]
    constructor
    · rintro ⟨a, ha⟩; exact (Sem.el2.inj ha).1
    · intro h; subst h; exact ⟨F, rfl⟩
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- **Membership pins the sort and the CARRIER, nothing more** (PROVED): a closure at a data sort that is not `err` is a
member of a function type's meaning `piTyAt R l' ds' out'` iff the sorts are equal and the two telescope codes have the
same carrier (the Lean type their elements are taken from). The telescopes themselves (domains, codomain, borrow flags)
are not compared: the code of a function type encodes its elements by the carrier's tag alone. -/
theorem closureAt_mem_iff (R : DataRead) (l l' : Nat) (φ : Future) (ds : List PiDom) (out : PiCod)
    (ds' : List PiDom) (out' : PiCod) (g : List Sem → Option BodyOut) (hl : 1 ≤ l)
    (hne : closureAt R l φ ds out g ≠ .err) :
    (closureAt R l φ ds out g ∈ₛ[R] piTyAt R l' ds' out') ↔ l = l' ∧ CarrierEq R l ds' out' ds out := by
  match l, hl, hne with
  | 1, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl0 R) φ _ g hne
    show closureL (lvl0 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF, el0_mem_piTyAt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | 2, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl1 R) φ _ g hne
    show closureL (lvl1 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF, el1_mem_piTyAt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | 3, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl2 R) φ _ g hne
    show closureL (lvl2 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF, el2_mem_piTyAt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | n + 4, _, hne => exact absurd rfl hne

/-- At sort `0` a closure is the token `⋆`, whatever its domains and codomain. -/
theorem closureAt_zero (R : DataRead) (φ : Future) (ds : List PiDom) (out : PiCod) (g : List Sem → Option BodyOut) :
    closureAt R 0 φ ds out g = .proof := rfl

/-! ## The pair: two different function types, one carrier -/

/-- One parameter: a borrow of the empty proposition. -/
def dsRefE : List PiDom := [⟨true, fun _ => TyM.prop False⟩]
/-- One parameter: the empty proposition, by value. -/
def dsValE : List PiDom := [⟨false, fun _ => TyM.prop False⟩]
/-- The codomain `Nat`. -/
def outNatE : PiCod := ⟨false, fun _ => TyM.nat⟩

/-- **Different meanings** (PROVED): the first parameter's borrow flag, read off each type's code, differs. -/
theorem piTy_ref_ne_val (R : DataRead) : piTyAt R 1 dsRefE outNatE ≠ piTyAt R 1 dsValE outNatE := by
  intro h
  have := congrArg (fun T => T.paramAt? R []) h
  simp [TyM.paramAt?, piTyAt, piTyL, telL, telParamL, dsRefE, dsValE] at this

/-- **One carrier** (PROVED): both are functions out of `PLift False`, and the codomain families agree by `funext`. -/
theorem carrier_ref_val (R : DataRead) : CarrierEq R 1 dsValE outNatE dsRefE outNatE := by
  show ((a : PLift False) → _) = ((a : PLift False) → _)
  exact congrArg (fun C : PLift False → Type => (a : PLift False) → C a) (funext fun a => a.down.elim)

/-- Every closure of the first type is built (its function is vacuous). -/
theorem clo_ref_ne_err (R : DataRead) (φ : Future) (g : List Sem → Option BodyOut) :
    closureAt R 1 φ dsRefE outNatE g ≠ .err := by
  show closureL (lvl0 R) φ _ g ≠ .err
  unfold closureL
  rw [show (telL (lvl0 R) dsRefE [] PUnit outNatE).2 = .param PUnit true (PLift False) (.prop False) _ _ from rfl]
  simp only [mkTelL]
  rw [dif_pos (fun x => x.down.elim)]
  simp

/-- **A closure is a member of a function type other than its own** (PROVED): every closure of `Π(h : &E). Nat` is a
member of `Π(h : E). Nat` (`E` the empty proposition), a different meaning. Membership does not pin the type. -/
theorem clo_mem_other (R : DataRead) (φ : Future) (g : List Sem → Option BodyOut) :
    closureAt R 1 φ dsRefE outNatE g ∈ₛ[R] piTyAt R 1 dsValE outNatE ∧
      piTyAt R 1 dsValE outNatE ≠ piTyAt R 1 dsRefE outNatE :=
  ⟨(closureAt_mem_iff R 1 1 φ dsRefE outNatE dsValE outNatE g (Nat.le_refl 1) (clo_ref_ne_err R φ g)).2
      ⟨rfl, carrier_ref_val R⟩,
    fun h => piTy_ref_ne_val R h.symm⟩

end Ochr.Meaning
