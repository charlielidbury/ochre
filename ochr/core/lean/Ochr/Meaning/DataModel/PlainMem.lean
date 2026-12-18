import Ochr.Meaning.DataModel.ReadMember

/-!
# A plain whole open member is a member (lead112; restated lead114)

[Repack]'s model half (`Steps/MasterPlace.lean`, `RepackSoundM`) asks that the content a read finds be a CLOSED
member of its type where the checker's test passed. The checker's test passes WITHOUT looking at a value with no
dependent constructor (`Machine.hasDependent`); the model reads every field of such a value at its shape
(`readTy_of_not_dep`). "An open member that is whole and has no dependent field is a member" is FALSE as worded: open
membership (`OMem`) admits whole states no checker value means (the walk, constructor by constructor, lead112):

1. a whole number in its TUPLE form, `.dat natDecl natRec 1 [.el0 Nat 5]` at `Nat` (`OMem.succ`), at the top or in a
   field (`OField.fits` through `MovedOf.succ`: a field of shape `Nat` holding the tuple, below `.el0 Nat 6`);
2. a constructor value at a data code over a FOREIGN carrier: gone from open membership (lead113, RULING 1:
   `OMem.dat` asks `OwnData`).

`Plain` excludes 1 NODE BY NODE, only where the walk visits (lead114, the orchestrator's ruling): where a constructor
value that is not already a member sits at a data code (`Plain.dat`), the node is not a number in tuple form, its
constructor has no dependent field (the checker's own test, `IndDecl.dependent`, which `hasDependent` reads), and its
fields are plain at the types their shapes give them (at a junk leaf, which no read types, only "not a tuple-form
number at the top"). Inside a member (`Plain.mem`) nothing is asked, so a declaration named `Nat` among the program's
needs no condition. The walk needs no "the earlier fields are their own completion": the model's signature is the
universal one, which reads the earlier fields only at the constructor's index fields (`DataLib.projIdx`), and a
constructor with no dependent field has none (`shape_congr`). Then `plain_mem`: an open member that is whole and plain
is a member. PROVED below, by the walk.
-/

namespace Ochr.Meaning

theorem Sem.whole_dat {n : IndDecl} {r : Rec} {c : Nat} {fs : List Sem} :
    (Sem.dat n r c fs).whole ↔ ∀ f ∈ fs, f.whole := by
  rw [Sem.whole]

namespace DataModel

open Ochr.Meaning.DataLib

variable (dm : DataModel)

mutual
/-- **Plain at a type** (lead112; restated lead114): what open membership needs besides wholeness to give membership.
A member (nothing is asked inside it); or no constructor value (open membership then admits only members and
`moved`); or a constructor value at a data code of `d` at `r'` that is (a) not a number in tuple form, (b) of a
constructor with no dependent field (`IndDecl.dependent`, the checker's [Repack] skip's own test), and (c) whose
fields are plain at the types their shapes give them at the earlier fields (`shapeReadTy`; at a junk leaf, which no
read types, only (a) at the field's top). Conditions on TYPES and CONSTRUCTORS, none on records. -/
inductive Plain : TyM → Sem → Prop
  | mem {T : TyM} {s : Sem} : s ∈ₛ[dm.read] T → Plain T s
  | leaf {T : TyM} {s : Sem} : (∀ n r c fs, s ≠ .dat n r c fs) → Plain T s
  | dat {T : TyM} {d : IndDecl} {r' : Rec} {n : IndDecl} {r : Rec} {c : Nat} {fs : List Sem} :
      T.dataCode? = some (d, r') → ¬ (n = natDecl ∧ r = natRec ∧ c = 1) → d.dependent c = false →
      PlainFs d r' c 0 [] fs → Plain T (.dat n r c fs)

/-- The fields of a plain constructor value, one by one after the earlier ones. -/
inductive PlainFs : IndDecl → Rec → Nat → Nat → List Sem → List Sem → Prop
  | nil {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} : PlainFs d r c i e []
  | cons {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} {f : Sem} {fs : List Sem} :
      (∀ U, dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = some U → Plain U f) →
      (dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = none → ∀ gs, f ≠ .dat natDecl natRec 1 gs) →
      PlainFs d r c (i + 1) (e ++ [f]) fs → PlainFs d r c i e (f :: fs)
end

/-- No field of a constructor with no dependent field is dependent (the checker's `IndDecl.dependent`, "some field is
an index field", against the model's `IndDecl.fieldDependent`, "this field's type mentions an earlier one"). -/
theorem fieldDependent_of_dependent {d : IndDecl} {c : Nat} (h : d.dependent c = false) (i : Nat) :
    d.fieldDependent c i = false := by
  have hix : d.indexFields c = [] := by simpa [IndDecl.dependent, List.isEmpty_iff] using h
  unfold IndDecl.fieldDependent
  cases hc : d.ctors[c]? with
  | none => rfl
  | some p =>
    obtain ⟨nm, fs⟩ := p
    simp only [Option.bind_some]
    cases hi : fs[i]? with
    | none => rfl
    | some q =>
      obtain ⟨x, FT⟩ := q
      cases hr : d.fieldRefs c FT with
      | nil => simp [hr]
      | cons j js =>
        exfalso
        have hj : j ∈ d.fieldRefs c FT := by rw [hr]; exact List.mem_cons_self ..
        have hx : (x, FT) ∈ fs := List.mem_iff_getElem?.2 ⟨i, hi⟩
        have hmem : j ∈ d.indexFields c := by
          simp only [IndDecl.fieldRefs, hc, Option.map_some, Option.getD_some, List.mem_filterMap] at hj
          obtain ⟨v, -, hv⟩ := hj
          split at hv
          · rename_i hb
            simp only [Option.some.injEq] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            simp only [IndDecl.indexFields, hc, Option.map_some, Option.getD_some, List.mem_filter, List.mem_range,
              List.any_eq_true]
            refine ⟨by omega, (x, FT), hx, ?_⟩
            simp [hr]
          · cases hv
        rw [hix] at hmem
        cases hmem

/-- With no dependent field the earlier fields are read at no position (`projIdx`). -/
theorem projIdx_of_not_dependent {d : IndDecl} {c : Nat} (h : d.dependent c = false) (es : List Small) :
    projIdx d c es = List.replicate es.length .other := by
  have hix : d.indexFields c = [] := by simpa [IndDecl.dependent, List.isEmpty_iff] using h
  simp only [projIdx, hix, List.contains_nil, Bool.false_eq_true, if_false]
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp)

/-- **A field's shape in a constructor with no dependent field does not depend on the earlier fields** (the universal
signature, `uShape`, reads them only at the index fields). -/
theorem shape_congr {d : IndDecl} {r : Rec} {c i : Nat} (h : d.dependent c = false) {es₁ es₂ : List Small}
    (hl : es₁.length = es₂.length) : dm.sig.shape d r c i es₁ = dm.sig.shape d r c i es₂ := by
  show uShape d r c i es₁ = uShape d r c i es₂
  simp only [uShape, projIdx_of_not_dependent h, hl]

/-- The members of the data code over the model's own carrier are the declaration's members at the record. -/
theorem mem_rawTy_iff {d : IndDecl} {r : Rec} {s : Sem} : s ∈ₛ[dm.read] dm.rawTy d r ↔ dm.Mem d r s := by
  show (∃ a, dm.read.read d r (dm.car d r) a = s) ↔ _
  simp only [read_car]
  exact (dm.mem_iff_meanC d r s).symm

/-- **A member of the type a shape is read at fits the shape** (the converse of `fits_readTy`). -/
theorem fits_of_mem_shapeReadTy {sh : Shape} {f : Sem} {U : TyM} (hU : dm.shapeReadTy sh = some U)
    (hf : f ∈ₛ[dm.read] U) : FitsOneM dm.sig sh f := by
  cases sh with
  | leaf B c =>
    simp only [shapeReadTy] at hU
    split at hU
    · cases hU
    · rename_i hown
      cases hU
      obtain ⟨b, rfl⟩ := hf
      refine ⟨b, ?_⟩
      cases c with
      | data d r A =>
        have hA : B ≠ dm.car d r := fun h => hown ⟨d, r, rfl, h⟩
        show _ = dm.readFn d r B b
        simp only [readFn, dif_neg hA, encLeaf]
      | err => exact b.elim
      | prop P => rfl
      | nat => rfl
      | unit => rfl
      | pi C t => rfl
  | sub d r =>
    simp only [shapeReadTy, Option.some.injEq] at hU
    subst hU
    exact (dm.mem_rawTy_iff).1 hf
  | prf d r =>
    simp only [shapeReadTy, Option.some.injEq] at hU
    subst hU
    obtain ⟨⟨⟨x⟩⟩, rfl⟩ := hf
    exact ⟨rfl, _, (dm.mem_iff_meanC d r _).2 ⟨x, rfl⟩⟩

variable {dm} {Γ : List IndDecl}

/-- **At a shape no read types (a junk leaf), a whole value whose completion fits fits**, unless it is a number in
tuple form at the top: a leaf's members are no constructor values, so only `MovedOf.succ` could change it. -/
theorem fitsOne_noRead_of_movedOf {sh : Shape} {f t : Sem} (hU : dm.shapeReadTy sh = none) (hm : MovedOf Γ f t)
    (hw : f.whole) (hnt : ∀ gs, f ≠ .dat natDecl natRec 1 gs) (ht : FitsOneM dm.sig sh t) : FitsOneM dm.sig sh f := by
  cases sh with
  | sub d r => simp [shapeReadTy] at hU
  | prf d r => simp [shapeReadTy] at hU
  | leaf B c =>
    obtain ⟨b, hb⟩ := ht
    cases hm with
    | moved => simp [Sem.whole] at hw
    | refl => exact ⟨b, hb⟩
    | dat _ =>
      cases c with
      | err => exact b.elim
      | _ => simp [encLeaf] at hb
    | succ _ => exact absurd rfl (hnt _)

mutual
/-- **A plain whole value whose completion is a member is a member** (lead114): `MovedOf.succ` meets `Plain.dat`'s
tuple clause, `MovedOf.dat` recurses field by field at the same shapes (`shape_congr`). -/
theorem mem_of_movedOf : ∀ {U : TyM} {f t : Sem}, MovedOf Γ f t → f.whole → dm.Plain U f → t ∈ₛ[dm.read] U →
    f ∈ₛ[dm.read] U
  | _, _, _, .moved _, hw, _, _ => absurd hw (by simp [Sem.whole])
  | _, _, _, .refl _, _, _, ht => ht
  | _, _, _, .succ _, _, hP, _ => by
    cases hP with
    | mem h => exact h
    | leaf h => exact absurd rfl (h _ _ _ _)
    | dat _ hnt _ _ => exact absurd ⟨rfl, rfl, rfl⟩ hnt
  | _, _, _, .dat (fs := fs) hl, hw, hP, ht => by
    cases hP with
    | mem h => exact h
    | leaf h => exact absurd rfl (h _ _ _ _)
    | dat hdc _ hnd hpf =>
      have hown := dm.ownData_of_dat_mem hdc ht
      rw [hown.2] at ht ⊢
      obtain ⟨c', gs', he, hfit⟩ := (DataLib.mem_iff dm.sig _ _ _).1 ht
      simp only [Sem.dat.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact (DataLib.mem_iff dm.sig _ _ _).2
        ⟨c', fs, rfl, fitsM_of_movedOfList hl (Sem.whole_dat.1 hw) hnd hpf hfit rfl⟩

/-- The fields: a plain whole telescope whose completion fits, fits (at any earlier fields of the same length). -/
theorem fitsM_of_movedOfList : ∀ {fs gs : List Sem} {d : IndDecl} {r : Rec} {c i k : Nat} {e : List Sem}
    {es : List Small}, MovedOfList Γ fs gs → (∀ f ∈ fs, f.whole) → d.dependent c = false →
    dm.PlainFs d r c i e fs → FitsM dm.sig d r c i k es gs → es.length = e.length →
    FitsM dm.sig d r c i k (e.map Sem.small) fs
  | _, _, _, _, _, _, k, _, _, .nil, _, _, _, hF, _ => by
    cases k with
    | zero => rfl
    | succ k => obtain ⟨_, _, h, _⟩ := hF; cases h
  | _, _, d, r, c, i, k, e, es, .cons (f := f) hf hl, hw, hnd, hpf, hF, hlen => by
    cases hpf with
    | cons hPU hPN hpfs =>
      cases k with
      | zero => cases hF
      | succ k =>
        obtain ⟨g', gs', hgs, hg, hrest⟩ := hF
        cases hgs
        have hwf := hw f (List.mem_cons_self ..)
        have hsh : dm.sig.shape d r c i es = dm.sig.shape d r c i (e.map Sem.small) :=
          dm.shape_congr hnd (by simp [hlen])
        rw [hsh] at hg
        refine ⟨f, _, rfl, ?_, ?_⟩
        · cases hU : dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) with
          | some U =>
            exact dm.fits_of_mem_shapeReadTy hU (mem_of_movedOf hf hwf (hPU U hU) (dm.fits_readTy hg hU))
          | none => exact fitsOne_noRead_of_movedOf hU hf hwf (hPN hU) hg
        · have := fitsM_of_movedOfList hl (fun x h => hw x (List.mem_cons_of_mem _ h)) hnd hpfs hrest
            (by simp [hlen])
          simpa [List.map_append] using this
end

mutual
/-- **A plain whole open member is a member** (lead112; restated lead114: no "no tuple-form number anywhere"; MODEL;
PROVED): (i) of `RepackSoundM`'s split. The walk: `moved` is not whole; a member is one; a tuple-form number meets
`Plain`'s tuple clause; a constructor value at its own data type (`OMem.dat`, `OwnData`) is a member (`Plain.mem`) or
a plain node, whose fields fit their shapes (`ofields_fitsM`). -/
theorem plain_mem : ∀ {T : TyM} {v : Sem}, dm.OMem Γ T v → v.whole → dm.Plain T v → v ∈ₛ[dm.read] T
  | _, _, .moved _, hw, _ => absurd hw (by simp [Sem.whole])
  | _, _, .mem h, _, _ => h
  | _, _, .succ _ _ _, _, hP => by
    cases hP with
    | mem h => exact h
    | leaf h => exact absurd rfl (h _ _ _ _)
    | dat _ hnt _ _ => exact absurd ⟨rfl, rfl, rfl⟩ hnt
  | _, _, .dat (d := d) (r := r) (c := c) (fs := fs) hown hc hlen hfs, hw, hP => by
    cases hP with
    | mem h => exact h
    | leaf h => exact absurd rfl (h _ _ _ _)
    | dat hdc _ hnd hpf =>
      rw [hown.1] at hdc
      cases hdc
      have hfit := ofields_fitsM hfs (Sem.whole_dat.1 hw) hnd hpf
      rw [hlen] at hfit
      exact (hown.2 _).2 ((DataLib.mem_iff dm.sig d r _).2 ⟨⟨c, hc⟩, fs, rfl, hfit⟩)

/-- The fields of a plain whole open constructor value fit their shapes, field by field. -/
theorem ofields_fitsM : ∀ {d : IndDecl} {r : Rec} {c i : Nat} {e fs : List Sem}, dm.OFields Γ d r c i e fs →
    (∀ f ∈ fs, f.whole) → d.dependent c = false → dm.PlainFs d r c i e fs →
    FitsM dm.sig d r c i fs.length (e.map Sem.small) fs
  | _, _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, e, _, .cons (f := f) hf hfs, hw, hnd, hpf => by
    cases hpf with
    | cons hPU hPN hpfs =>
      have hwf := hw f (List.mem_cons_self ..)
      refine ⟨f, _, rfl, ofield_fits hf hwf hnd hPU hPN, ?_⟩
      have := ofields_fitsM hfs (fun g h => hw g (List.mem_cons_of_mem _ h)) hnd hpfs
      simpa [List.map_append] using this

/-- One field of a plain whole open constructor value with no dependent field fits its shape: at a completion of the
earlier fields, which the shape does not read (`shape_congr`). -/
theorem ofield_fits : ∀ {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} {f : Sem}, dm.OField Γ d r c i e f →
    f.whole → d.dependent c = false →
    (∀ U, dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = some U → dm.Plain U f) →
    (dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = none → ∀ gs, f ≠ .dat natDecl natRec 1 gs) →
    FitsOneM dm.sig (dm.sig.shape d r c i (e.map Sem.small)) f
  | _, _, _, _, _, _, .moved, hw, _, _, _ => absurd hw (by simp [Sem.whole])
  | d, r, c, i, e, _, .fits e' t hl _ hmo hfit, hw, hnd, hPU, hPN => by
    have hsh : dm.sig.shape d r c i (e'.map Sem.small) = dm.sig.shape d r c i (e.map Sem.small) :=
      dm.shape_congr hnd (by simp [movedOfList_length hl])
    rw [hsh] at hfit
    cases hU : dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) with
    | some U => exact dm.fits_of_mem_shapeReadTy hU (mem_of_movedOf hmo hw (hPU U hU) (dm.fits_readTy hfit hU))
    | none => exact fitsOne_noRead_of_movedOf hU hmo hw (hPN hU) hfit
  | d, r, c, i, e, _, .at e' U hl hU hO, hw, hnd, hPU, _ => by
    have hsh : dm.sig.shape d r c i (e'.map Sem.small) = dm.sig.shape d r c i (e.map Sem.small) :=
      dm.shape_congr hnd (by simp [movedOfList_length hl])
    rw [readTy_of_not_dep dm (fieldDependent_of_dependent hnd _), hsh] at hU
    exact dm.fits_of_mem_shapeReadTy hU (plain_mem hO hw (hPU U hU))
end

end DataModel

end Ochr.Meaning
