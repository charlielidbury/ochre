import Ochr.Meaning.DataModel.PlainMem
import Ochr.Meaning.Strict.Good

/-!
# Open membership along a read path (lead136, 19 December)

`Strict.SGood.bind` makes a binding's content GOOD at its stored type (`GoodVal`: an open member, or a type value
or `⋆` at `err`) at the ROOT; [Repack]'s model half (`Steps/MasterPlace.lean`, `RepackSkipG`) needs the same of the
content a read finds at the END of the place's path. `follow_good` (`ReadMember.lean`) is the closed version. Here:
`goodVal_follow`, a path keeps `GoodVal` at the type the read gives, through `*`, a number's predecessor, `⋆`'s
fields and every field of a constructor with NO dependent field (`shape_congr`: such a field's shape ignores the
earlier fields, so the completion `OField` speaks of reads the same type). A field of a DEPENDENT constructor is read
at a type computed from the ACTUAL earlier fields, while `OField` types it at a COMPLETION of them (a moved earlier
field completed): there the step is taken as a hypothesis (`DepStepsGood`), the one kind the model alone cannot give.
-/

namespace Ochr.Meaning.DataModel

open Ochr Ochr.Meaning Ochr.Meaning.DataLib Ochr.Meaning.Strict

variable {dm : DataModel} {Γ : List IndDecl}

/-- The field at position `j` of an open constructor value's fields, after the earlier ones. -/
theorem ofields_get : ∀ {d : IndDecl} {r : Rec} {c i : Nat} {e fs : List Sem}, dm.OFields Γ d r c i e fs →
    ∀ (j : Nat) (f : Sem), fs[j]? = some f → dm.OField Γ d r c (i + j) (e ++ fs.take j) f
  | _, _, _, _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, _, _, _, .cons hg _, 0, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simpa using hg
  | _, _, _, i, e, _, .cons (f := g) _ hgs, j + 1, f, h => by
    simp only [List.getElem?_cons_succ] at h
    have := ofields_get hgs j f h
    rw [show i + 1 + j = i + (j + 1) by omega, List.append_assoc, List.singleton_append] at this
    simpa using this

/-- **A field of an open constructor value with no dependent field is an open member of the type the read gives it**
at the actual earlier fields (`shape_congr`: the completion `OField` reads at has the same shape). -/
theorem ofield_omem_readTy {d : IndDecl} {r : Rec} {c i : Nat} {e : List Sem} {f : Sem} {U : TyM}
    (hf : dm.OField Γ d r c i e f) (hnd : d.dependent c = false) (hU : dm.readTy Γ d r c i e f = some U) :
    dm.OMem Γ U f := by
  rw [readTy_of_not_dep dm (fieldDependent_of_dependent hnd _)] at hU
  cases hf with
  | moved => exact .moved U
  | fits e' t hl htw hmo hfit =>
    have hsh : dm.sig.shape d r c i (e'.map Sem.small) = dm.sig.shape d r c i (e.map Sem.small) :=
      dm.shape_congr hnd (by simp [movedOfList_length hl])
    rw [hsh] at hfit
    exact omem_of_below (dm := dm) hmo htw (dm.fits_readTy hfit hU)
  | «at» e' U' hl hU' hO =>
    have hsh : dm.sig.shape d r c i (e'.map Sem.small) = dm.sig.shape d r c i (e.map Sem.small) :=
      dm.shape_congr hnd (by simp [movedOfList_length hl])
    rw [readTy_of_not_dep dm (fieldDependent_of_dependent hnd _), hsh, hU] at hU'
    cases hU'; exact hO

/-- **A field read keeps a good value good**, where the value is no constructor value of a dependent constructor and
the read is not at constructor `1` of a number in tuple form (no read `Sem.step` makes is). -/
theorem goodVal_stepField {T U : TyS} {c i : Nat} {w x : Sem} (hw : GoodVal dm Γ w T.m)
    (hnd : ∀ n r c' fs, w = .dat n r c' fs → n.dependent c' = false)
    (hnat : ∀ r gs, w = .dat natDecl r 1 gs → c ≠ 1)
    (h : Sem.stepField dm Γ T c i w = some (x, U)) : GoodVal dm Γ x U.m := by
  rcases hw with hO | ⟨-, ⟨X, rfl⟩ | rfl⟩
  · obtain ⟨Tm, hTm⟩ : ∃ Tm, T.m = Tm := ⟨_, rfl⟩
    rw [hTm] at hO
    cases hO with
    | moved => simp [Sem.stepField] at h
    | mem hm =>
      rcases stepField_good (Γ := Γ) (T := T) (.inl (by rw [hTm]; exact hm)) h with h' | ⟨h1, h2⟩
      · exact .inl (.mem h')
      · exact .inr ⟨h1, h2⟩
    | succ n _ _ =>
      simp only [Sem.stepField] at h
      split at h
      · split at h
        · rename_i hcond; exact absurd hcond.2.symm (hnat _ _ rfl)
        · cases h
      · cases h
    | dat hown _ _ hof =>
      simp only [Sem.stepField, hTm, hown.1] at h
      split at h
      · rename_i hcond
        obtain ⟨-, rfl⟩ := hcond
        split at h
        · rename_i f hf
          cases hU : dm.readTy Γ _ _ _ i (List.take i _) f with
          | none => rw [hU] at h; cases h
          | some U' =>
            rw [hU] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ofields_get hof i f hf
            simp only [Nat.zero_add, List.nil_append] at hf'
            exact .inl (ofield_omem_readTy hf' (hnd _ _ _ _ rfl) hU)
        · cases h
      · cases h
  · simp [Sem.stepField] at h
  · simp only [Sem.stepField, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, .inr rfl⟩

/-- **One step of a read keeps a good value good**, where the value is no constructor value of a dependent
constructor: `*`; a number's predecessor (a member of `Nat`; a tuple-form number's predecessor at a type with no data
code is open by `OMem.succ`); a field (`goodVal_stepField`). -/
theorem goodVal_step {T U : TyS} {st : Step} {w x : Sem} (hw : GoodVal dm Γ w T.m)
    (hnd : ∀ n r c' fs, w = .dat n r c' fs → n.dependent c' = false)
    (h : Sem.step dm Γ T st w = some (x, U)) : GoodVal dm Γ x U.m := by
  cases st with
  | deref =>
    simp only [Sem.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hw
  | proj k =>
    cases k with
    | zero =>
      simp only [Sem.step] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl (.mem ⟨_, rfl⟩)
      · cases h
      · split at h
        · have hdc : T.m.dataCode? = none := by assumption
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases hw with hO | ⟨-, ⟨X, hX⟩ | hX⟩
          · obtain ⟨Tm, hTm⟩ : ∃ Tm, T.m = Tm := ⟨_, rfl⟩
            rw [hTm] at hO hdc
            cases hO with
            | mem hm => obtain ⟨_, hdc', -⟩ := mem_dat_inv dm hm; rw [hdc] at hdc'; cases hdc'
            | succ _ _ hO' => exact .inl hO'
            | dat hown _ _ _ => have h1 := hown.1; rw [hdc] at h1; cases h1
          · cases hX
          · cases hX
        · exact goodVal_stepField hw hnd (fun _ _ _ => by decide) h
    | succ k => exact goodVal_stepField hw hnd (fun _ _ _ => by decide) h
  | field g =>
    simp only [Sem.step] at h
    split at h
    · split at h
      · rename_i hcond
        exact goodVal_stepField hw hnd (fun _ _ e => by cases e; exact absurd rfl hcond.2) h
      · cases h
    · rename_i hnot
      exact goodVal_stepField hw hnd (fun _ _ e => absurd e (hnot _ _ _ _)) h

/-- **The steps of a read path through DEPENDENT constructor values are good**: at each step whose value is a
constructor value of a dependent constructor, what the step reads is good at the type it gives (the hypothesis
`goodVal_follow` takes; every other step it proves). -/
def DepStepsGood (dm : DataModel) (Γ : List IndDecl) : TyS → Sem → List Step → Prop
  | _, _, [] => True
  | T, w, st :: sts =>
    ((∃ n r c fs, w = .dat n r c fs ∧ n.dependent c = true) →
        ∀ x U, Sem.step dm Γ T st w = some (x, U) → GoodVal dm Γ x U.m) ∧
      ∀ x U, Sem.step dm Γ T st w = some (x, U) → DepStepsGood dm Γ U x sts

/-- **The open read lemma** (lead136; PROVED): a read path keeps a good value (an open member, or a type value or `⋆`
at `err`) good at the type the read gives, where its steps through dependent constructor values are
(`DepStepsGood`). -/
theorem goodVal_follow : ∀ (steps : List Step) {T U : TyS} {w x : Sem}, GoodVal dm Γ w T.m →
    DepStepsGood dm Γ T w steps → Sem.follow dm Γ T w steps = some (x, U) → GoodVal dm Γ x U.m
  | [], T, U, w, x, hw, _, h => by
    simp only [Sem.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hw
  | st :: sts, T, U, w, x, hw, hd, h => by
    simp only [Sem.follow] at h
    cases hs : Sem.step dm Γ T st w with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨w', T'⟩ := p
      rw [hs] at h
      have hw' : GoodVal dm Γ w' T'.m := by
        by_cases hdep : ∃ n r c fs, w = .dat n r c fs ∧ n.dependent c = true
        · exact hd.1 hdep w' T' hs
        · refine goodVal_step hw (fun n r c fs e => ?_) hs
          cases hb : n.dependent c
          · rfl
          · exact absurd ⟨n, r, c, fs, e, hb⟩ hdep
      exact goodVal_follow sts hw' (hd.2 w' T' hs) h

end DataModel

end Ochr.Meaning
