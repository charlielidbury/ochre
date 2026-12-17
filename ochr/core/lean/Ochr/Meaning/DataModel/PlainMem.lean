import Ochr.Meaning.DataModel.ReadMember

/-!
# A plain whole open member is a member (lead112)

[Repack]'s model half (`Steps/MasterPlace.lean`, `RepackSoundM`) asks that the content a read finds be a CLOSED
member of its type where the checker's test passed. The checker's test passes WITHOUT looking at a value with no
dependent constructor (`Machine.hasDependent`); the model reads every field of such a value at its shape
(`readTy_of_not_dep`). "An open member that is whole and has no dependent field is a member" is FALSE as worded: open
membership (`OMem`) admits three whole states no checker value means (the walk, constructor by constructor, lead112):

1. a whole number in its TUPLE form, `.dat "Nat" natRec 1 [.el0 Nat 5]` at `Nat` (`OMem.succ`), at the top or in a
   field (`OField.fits` through `MovedOf.succ`: a field of shape `Nat` holding the tuple, below `.el0 Nat 6`), and an
   earlier field in that form changes the shapes of the later ones (the completion `e'` of `OField`);
2. a constructor value at a data code over a FOREIGN carrier (`OMem.dat` asks only `dataCode?`) at the top (lead111);
3. the same in a FIELD: a constructor value in a field whose shape is a leaf holding a data code over a foreign carrier
   (`Box` at a record whose type parameter is such a code, holding `Nil`: `OField.at` reads it at the leaf's type, and
   `OMem.dat` admits it there; the leaf's members are tagged elements, `encLeaf`). A carrier condition at the top only
   misses it.

`Plain` excludes 2 and 3 node by node (where a constructor value that is not already a member sits at a data code,
the code is over the model's own carrier and its constructor has no dependent field, and its fields are plain at the
types their shapes give them: conditions on types and constructors only, no record agreement, which open membership
gives), and `Sem.NoTuple` excludes 1 everywhere. Then `plain_mem`: an open member that is whole, has no tuple-form
number and is plain is a member. PROVED below, by the walk.
-/

namespace Ochr.Meaning

/-- No number in its tuple form anywhere in the value: no constructor value named `Nat` at `natRec` with constructor
`1` (the form `OMem.succ` and `MovedOf.succ` make; `Sem.succAt` never builds it around a whole predecessor). -/
def Sem.NoTuple : Sem → Prop
  | .dat n r c fs => ¬ (n = "Nat" ∧ r = natRec ∧ c = 1) ∧ ∀ f ∈ fs, f.NoTuple
  | _ => True

theorem Sem.noTuple_dat {n : String} {r : Rec} {c : Nat} {fs : List Sem} :
    (Sem.dat n r c fs).NoTuple ↔ ¬ (n = "Nat" ∧ r = natRec ∧ c = 1) ∧ ∀ f ∈ fs, f.NoTuple := by
  rw [Sem.NoTuple]

theorem Sem.whole_dat {n : String} {r : Rec} {c : Nat} {fs : List Sem} :
    (Sem.dat n r c fs).whole ↔ ∀ f ∈ fs, f.whole := by
  rw [Sem.whole]

namespace DataModel

open Ochr.Meaning.DataLib

variable (dm : DataModel)

mutual
/-- **Plain at a type** (lead112): what open membership needs besides wholeness to give membership. A member; or
no constructor value (open membership then admits only members and `moved`); or a constructor value such that, where
the type is a data code at all, (a) the code is over the model's OWN carrier (`rawTy`: the type alone, no record
agreement asked: `OMem.dat` gives that), (b) the code's declaration's constructor has NO dependent field
(`IndDecl.fieldDependent`; the checker's `IndDecl.dependent`, which its [Repack] skip `hasDependent` reads, is "some
field is dependent"), and (c) each field is plain at the type its shape gives it at the earlier fields
(`shapeReadTy`; a junk leaf, which no read types, asks nothing). Three conditions on TYPES and CONSTRUCTORS, none on
records. -/
inductive Plain : TyM → Sem → Prop
  | mem {T : TyM} {s : Sem} : s ∈ₛ[dm.read] T → Plain T s
  | leaf {T : TyM} {s : Sem} : (∀ n r c fs, s ≠ .dat n r c fs) → Plain T s
  | dat {T : TyM} {n : String} {r : Rec} {c : Nat} {fs : List Sem} :
      (∀ d r', T.dataCode? = some (d, r') → T = dm.rawTy d r') →
      (∀ d r', T.dataCode? = some (d, r') → ∀ i, d.fieldDependent c i = false) →
      (∀ d r', T.dataCode? = some (d, r') → PlainFs d r c 0 [] fs) →
      Plain T (.dat n r c fs)

/-- The fields of a plain constructor value, one by one after the earlier ones. -/
inductive PlainFs : IndDecl → Rec → Nat → Nat → List Sem → List Sem → Prop
  | nil {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} : PlainFs d r c i e []
  | cons {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} {f : Sem} {fs : List Sem} :
      (∀ U, dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = some U → Plain U f) →
      PlainFs d r c (i + 1) (e ++ [f]) fs → PlainFs d r c i e (f :: fs)
end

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

mutual
/-- **Below a whole value with no tuple-form number is only itself** (`MovedOf.succ` is the one step that changes a
whole value: a number's tuple form above its `el0`). -/
theorem movedOf_eq_of_whole : ∀ {f t : Sem}, MovedOf Γ f t → f.whole → f.NoTuple → f = t
  | _, _, .moved _, hw, _ => absurd hw (by simp [Sem.whole])
  | _, _, .refl _, _, _ => rfl
  | _, _, .dat hl, hw, hn => by
    rw [movedOfList_eq_of_whole hl (Sem.whole_dat.1 hw) (Sem.noTuple_dat.1 hn).2]
  | _, _, .succ _, _, hn => absurd ⟨rfl, rfl, rfl⟩ (Sem.noTuple_dat.1 hn).1

/-- The same, field by field. -/
theorem movedOfList_eq_of_whole : ∀ {fs gs : List Sem}, MovedOfList Γ fs gs → (∀ f ∈ fs, f.whole) →
    (∀ f ∈ fs, f.NoTuple) → fs = gs
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hf hl, hw, hn => by
    rw [movedOf_eq_of_whole hf (hw _ (List.mem_cons_self ..)) (hn _ (List.mem_cons_self ..)),
      movedOfList_eq_of_whole hl (fun f h => hw f (List.mem_cons_of_mem _ h))
        (fun f h => hn f (List.mem_cons_of_mem _ h))]
end

mutual
/-- **A plain whole open member with no tuple-form number is a member** (lead112; MODEL; PROVED): (i) of
`RepackSoundM`'s split. The walk: `moved` is not whole; a member is one; a tuple-form number is excluded
(`NoTuple`); a constructor value at a data code is at the code's own carrier (`Plain.dat`; a member is one, `Plain.mem`; a
value that is no constructor value has no `dat` or `succ` derivation, `Plain.leaf`), and each field fits its shape
(`ofields_fitsM`). -/
theorem plain_mem : ∀ {T : TyM} {v : Sem}, dm.OMem Γ T v → v.whole → v.NoTuple → dm.Plain T v → v ∈ₛ[dm.read] T
  | _, _, .moved _, hw, _, _ => absurd hw (by simp [Sem.whole])
  | _, _, .mem h, _, _, _ => h
  | _, _, .succ _ _ _, _, hn, _ => absurd ⟨rfl, rfl, rfl⟩ (Sem.noTuple_dat.1 hn).1
  | _, _, .dat (d := d) (r := r) (c := c) (fs := fs) hdc hc hlen hfs, hw, hn, hP => by
    cases hP with
    | mem h => exact h
    | leaf h => exact absurd rfl (h _ _ _ _)
    | dat hT₀ hnd₀ hpf₀ =>
      have hpf := hpf₀ d r hdc
      have hnd := hnd₀ d r hdc
      have hT := hT₀ d r hdc
      clear hT₀ hnd₀ hpf₀
      subst hT
      have hfit := ofields_fitsM hfs (by simp) (Sem.whole_dat.1 hw) (Sem.noTuple_dat.1 hn).2 hnd hpf
      rw [hlen] at hfit
      exact dm.mem_rawTy_iff.2 ((DataLib.mem_iff dm.sig d r _).2 ⟨⟨c, hc⟩, fs, rfl, hfit⟩)

/-- The fields of a plain whole open constructor value fit their shapes, field by field. -/
theorem ofields_fitsM : ∀ {d : IndDecl} {r : Rec} {c i : Nat} {e fs : List Sem}, dm.OFields Γ d r c i e fs →
    (∀ x ∈ e, x.whole ∧ x.NoTuple) → (∀ f ∈ fs, f.whole) → (∀ f ∈ fs, f.NoTuple) →
    (∀ j, d.fieldDependent c j = false) → dm.PlainFs d r c i e fs →
    FitsM dm.sig d r c i fs.length (e.map Sem.small) fs
  | _, _, _, _, _, _, .nil, _, _, _, _, _ => rfl
  | _, _, _, _, e, _, .cons (f := f) hf hfs, he, hw, hn, hnd, hpf => by
    cases hpf with
    | cons hP hpfs =>
      have hwf := hw f (List.mem_cons_self ..)
      have hnf := hn f (List.mem_cons_self ..)
      refine ⟨f, _, rfl, ofield_fits hf he hwf hnf (hnd _) hP, ?_⟩
      have := ofields_fitsM hfs
        (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact he x hx
          · rw [List.mem_singleton.1 hx]; exact ⟨hwf, hnf⟩)
        (fun g h => hw g (List.mem_cons_of_mem _ h)) (fun g h => hn g (List.mem_cons_of_mem _ h)) hnd hpfs
      simpa [List.map_append] using this

/-- One field of a plain whole open constructor value, in a field that is not dependent, fits its shape. -/
theorem ofield_fits : ∀ {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} {f : Sem}, dm.OField Γ d r c i e f →
    (∀ x ∈ e, x.whole ∧ x.NoTuple) → f.whole → f.NoTuple → d.fieldDependent c i = false →
    (∀ U, dm.shapeReadTy (dm.sig.shape d r c i (e.map Sem.small)) = some U → dm.Plain U f) →
    FitsOneM dm.sig (dm.sig.shape d r c i (e.map Sem.small)) f
  | _, _, _, _, _, _, .moved, _, hw, _, _, _ => absurd hw (by simp [Sem.whole])
  | _, _, _, _, _, _, .fits e' t hl _ hmo hfit, he, hw, hn, _, _ => by
    rw [movedOfList_eq_of_whole hl (fun x h => (he x h).1) (fun x h => (he x h).2),
      movedOf_eq_of_whole hmo hw hn]
    exact hfit
  | _, _, _, _, _, _, .at e' U hl hU hO, he, hw, hn, hnd, hP => by
    rw [← movedOfList_eq_of_whole hl (fun x h => (he x h).1) (fun x h => (he x h).2)] at hU
    rw [readTy_of_not_dep dm hnd] at hU
    exact dm.fits_of_mem_shapeReadTy hU (plain_mem hO hw hn (hP U hU))
end

end DataModel

end Ochr.Meaning
