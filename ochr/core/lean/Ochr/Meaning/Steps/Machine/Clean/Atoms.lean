import Ochr.Meaning.Steps.Machine.Clean.Lend

/-!
# "Clean", constructor by constructor (mc3, 2026-12-06)

The leaves that BUILD values (`substV`, `renormV`, `mkEqM`, `ctorRefinement`, …) need "clean" of a value from "clean"
of its parts, and the parts from the whole. `ValClean` is four atom tests (`valClean_iff`); at each constructor the test
at its own atom is computed, so "clean" of `C(parts)` is "clean" of the parts plus, at a `&`-sensitive position (under
`&`, a parameter of an inductive type or of a constructor value, the type or a side of `Eq`), "not a borrow type and no
loan or mark" (`SensOk`), and in a recorded capture type "no loan or mark". A term is clean when every value it embeds is
(`termCleanA_iff`; mc13: and, root-sensitively, holds no borrow below its root, `termClean_split`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- No loan and no mark anywhere (a sealed program's holes, captures and recorded types included). -/
def NoLoan (v : Value) : Prop := v.anyAtom loanAtom = false

/-- **Clean where a type is read**: clean, not a borrow type, no loan or mark. -/
def SensOk (n : Nat) (v : Value) : Prop := ValClean n v ∧ v.isRefV = false ∧ NoLoan v

theorem valClean_iff {n : Nat} {v : Value} : ValClean n v ↔
    ((∀ σ, n ≤ σ → v.anyAtom (· == .abs σ) = false) ∧ v.anyAtom refAtom = false ∧ v.anyAtom sensLoanAtom = false ∧
      v.anyAtom rdAtom = false ∧ v.anyAtom closAtom = false) := by
  unfold ValClean RefOk
  rw [refMisplaced_eq_refAtom, loanMisplaced_eq]
  simp only [Bool.or_eq_false_iff]
  constructor
  · rintro ⟨ha, hr, ⟨hs, hd⟩, hc⟩
    refine ⟨fun σ hσ => ?_, hr, hs, hd, hc⟩
    cases e : v.anyAtom (· == .abs σ)
    · rfl
    · exact absurd (ha σ e) (Nat.not_lt.2 hσ)
  · rintro ⟨ha, hr, hs, hd, hc⟩
    refine ⟨fun σ hσ => Nat.lt_of_not_le fun hle => ?_, hr, ⟨hs, hd⟩, hc⟩
    have := ha σ hle
    simp only [Value.hasAbs] at hσ
    rw [this] at hσ; cases hσ

/-! ## An atom of a value, named -/

/-- The atom a successful atom test found: `P a`, and every test true at `a` is true of the whole. -/
def AtomOf (P : Value → Bool) (a : Value) (holds : (Value → Bool) → Prop) : Prop :=
  P a = true ∧ ∀ Q : Value → Bool, Q a = true → holds Q

mutual
theorem anyAtom_exists {P : Value → Bool} : ∀ (v : Value), v.anyAtom P = true →
    ∃ a, AtomOf P a (fun Q => v.anyAtom Q = true)
  | v, h => by
    by_cases hv : P v = true
    · exact ⟨v, hv, fun Q hQ => by cases v <;> simp [Value.anyAtom, hQ]⟩
    · have hv' : P v = false := by simpa using hv
      cases v with
      | succ w | tRef w | borrow _ w | gloan _ w =>
        simp only [Value.anyAtom, hv', Bool.false_or] at h
        obtain ⟨a, ha, hq⟩ := anyAtom_exists w h
        exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | tEq A b c =>
        simp only [Value.anyAtom, hv', Bool.false_or, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · obtain ⟨a, ha, hq⟩ := anyAtom_exists A h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
        · obtain ⟨a, ha, hq⟩ := anyAtom_exists b h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
        · obtain ⟨a, ha, hq⟩ := anyAtom_exists c h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | clo cs t rd | tPi cs t rd =>
        simp only [Value.anyAtom, hv', Bool.false_or, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · obtain ⟨a, ha, hq⟩ := anyAtomList_exists cs h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
        · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists t h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
        · obtain ⟨a, ha, hq⟩ := anyAtomRd_exists rd h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | sealed t =>
        simp only [Value.anyAtom, hv', Bool.false_or] at h
        obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists t h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | ind _ _ _ ps fs =>
        simp only [Value.anyAtom, hv', Bool.false_or, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨a, ha, hq⟩ := anyAtomList_exists ps h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
        · obtain ⟨a, ha, hq⟩ := anyAtomList_exists fs h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | tInd _ fs =>
        simp only [Value.anyAtom, hv', Bool.false_or] at h
        obtain ⟨a, ha, hq⟩ := anyAtomList_exists fs h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtom, hq Q hQ]⟩
      | _ => simp [Value.anyAtom, hv'] at h

theorem anyAtomList_exists {P : Value → Bool} : ∀ (vs : List Value), Value.anyAtomList P vs = true →
    ∃ a, AtomOf P a (fun Q => Value.anyAtomList Q vs = true)
  | [], h => by simp [Value.anyAtomList] at h
  | w :: ws, h => by
    simp only [Value.anyAtomList, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, hq⟩ := anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtomList, hq Q hQ]⟩
    · obtain ⟨a, ha, hq⟩ := anyAtomList_exists ws h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtomList, hq Q hQ]⟩

theorem anyAtomRd_exists {P : Value → Bool} : ∀ (rd : List (DeclInfo × Value)), Value.anyAtomRd P rd = true →
    ∃ a, AtomOf P a (fun Q => Value.anyAtomRd Q rd = true)
  | [], h => by simp [Value.anyAtomRd] at h
  | (_, w) :: ws, h => by
    simp only [Value.anyAtomRd, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, hq⟩ := anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtomRd, hq Q hQ]⟩
    · obtain ⟨a, ha, hq⟩ := anyAtomRd_exists ws h; exact ⟨a, ha, fun Q hQ => by simp [Value.anyAtomRd, hq Q hQ]⟩

theorem Term.anyAtom_exists {P : Value → Bool} : ∀ (t : Term), t.anyAtom P = true →
    ∃ a, AtomOf P a (fun Q => t.anyAtom Q = true)
  | t, h => by
    cases t with
    | val v =>
      simp only [Term.anyAtom] at h
      obtain ⟨a, ha, hq⟩ := anyAtom_exists v h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | assign _ u | succ u | ref u =>
      simp only [Term.anyAtom] at h
      obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists u h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | letIn _ u w | seq u w | cong u w | ascribe u w | matchNat _ u w =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists u h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | pi _ ds c =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists ds h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists c h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | fix _ _ ds c _ b =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists ds h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists c h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists b h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | call f as _ =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists f h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists as h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | eq u v w | id u v w =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists u h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists v h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | ctor _ _ _ ps as =>
      simp only [Term.anyAtom, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists ps h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
      · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists as h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | prim _ as | tind _ as =>
      simp only [Term.anyAtom] at h
      obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists as h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | matchInd _ _ as =>
      simp only [Term.anyAtom] at h
      obtain ⟨a, ha, hq⟩ := Term.anyAtomArms_exists as h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtom, hq Q hQ]⟩
    | _ => simp [Term.anyAtom] at h

theorem Term.anyAtomList_exists {P : Value → Bool} : ∀ (ts : List Term), Term.anyAtomList P ts = true →
    ∃ a, AtomOf P a (fun Q => Term.anyAtomList Q ts = true)
  | [], h => by simp [Term.anyAtomList] at h
  | w :: ws, h => by
    simp only [Term.anyAtomList, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtomList, hq Q hQ]⟩
    · obtain ⟨a, ha, hq⟩ := Term.anyAtomList_exists ws h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtomList, hq Q hQ]⟩

theorem Term.anyAtomArms_exists {P : Value → Bool} : ∀ (as : List (Hint × Term)), Term.anyAtomArms P as = true →
    ∃ a, AtomOf P a (fun Q => Term.anyAtomArms Q as = true)
  | [], h => by simp [Term.anyAtomArms] at h
  | (_, w) :: ws, h => by
    simp only [Term.anyAtomArms, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, hq⟩ := Term.anyAtom_exists w h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtomArms, hq Q hQ]⟩
    · obtain ⟨a, ha, hq⟩ := Term.anyAtomArms_exists ws h; exact ⟨a, ha, fun Q hQ => by simp [Term.anyAtomArms, hq Q hQ]⟩
end

theorem NoLoan.of_tyClean {n : Nat} {T : Value} (h : TyClean n T) : NoLoan T := by
  refine anyAtom_false_of (Q := fun a => match a with | .loan m | .gloan m _ => true | _ => false) ?_ ?_
  · intro a ha; cases a <;> simp_all [loanAtom]
  · cases e : T.anyAtom (fun a => match a with | .loan m | .gloan m _ => true | _ => false)
    · rfl
    · exfalso
      obtain ⟨a, ha, hq⟩ := anyAtom_exists T e
      cases a with
      | loan m =>
        have h1 : Value.hasLoan m T = true := hq _ (by simp)
        rw [h.2.1 m] at h1; cases h1
      | gloan m w =>
        have h1 : Value.hasLoan m T = true := hq _ (by simp)
        rw [h.2.1 m] at h1; cases h1
      | _ => simp at ha

theorem NoLoan.of_hasLoan {T : Value} (h : ∀ l, T.hasLoan l = false) : NoLoan T := by
  refine anyAtom_false_of (Q := fun a => match a with | .loan m | .gloan m _ => true | _ => false) ?_ ?_
  · intro a ha; cases a <;> simp_all [loanAtom]
  · cases e : T.anyAtom (fun a => match a with | .loan m | .gloan m _ => true | _ => false)
    · rfl
    · exfalso
      obtain ⟨a, ha, hq⟩ := anyAtom_exists T e
      cases a with
      | loan m =>
        have h1 : Value.hasLoan m T = true := hq _ (by simp)
        rw [h m] at h1; cases h1
      | gloan m w =>
        have h1 : Value.hasLoan m T = true := hq _ (by simp)
        rw [h m] at h1; cases h1
      | _ => simp at ha

/-- A clean type: clean, no loan or mark, and (mc13, design (α)) no borrow. -/
theorem tyClean_iff {n : Nat} {T : Value} : TyClean n T ↔ ValClean n T ∧ NoLoan T ∧ T.hasBorrow = false :=
  ⟨fun h => ⟨h.1, NoLoan.of_tyClean h, h.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun l => anyAtom_false_of
    (fun a ha => by cases a <;> simp_all [loanAtom]) h2, h3⟩⟩

/-! ## Constructor by constructor -/

section
variable {n : Nat}

theorem valClean_succ {w : Value} : ValClean n (.succ w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem valClean_borrow {l : Nat} {w : Value} : ValClean n (.borrow l w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem valClean_gloan {l : Nat} {w : Value} : ValClean n (.gloan l w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem sensOk_iff {v : Value} : SensOk n v ↔ ValClean n v ∧ v.isRefV = false ∧ v.anyAtom loanAtom = false := Iff.rfl

theorem valClean_tRef {A : Value} : ValClean n (.tRef A) ↔ SensOk n A := by
  simp only [sensOk_iff, NoLoan, valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom]
  simp [BEq.beq, Value.beq]
  constructor <;> intro h <;> simp_all

end

/-! ## A term is clean when every value it embeds is -/

theorem refOk_iff {v : Value} : RefOk v ↔
    (v.anyAtom refAtom = false ∧ v.anyAtom sensLoanAtom = false ∧ v.anyAtom rdAtom = false ∧ v.anyAtom closAtom = false) := by
  unfold RefOk; rw [refMisplaced_eq_refAtom, loanMisplaced_eq]; simp only [Bool.or_eq_false_iff, and_assoc]

/-- The three counter-free atom tests of a term at once. -/
def TermRefOk (t : Term) : Prop :=
  t.anyAtom refAtom = false ∧ t.anyAtom sensLoanAtom = false ∧ t.anyAtom rdAtom = false ∧ t.anyAtom closAtom = false

/-- A sealed block head's atom walk covers its body and codomain (lead102: `valsOk` descends there). -/
theorem anyAtom_sealedParts {P : Value → Bool} {self : Hint} {hs : List Hint} {ds : List Term} {c body : Term}
    {rd : List (DeclInfo × Value)} (h : (Term.val (.clo [] (.fix self hs ds c none body) rd)).anyAtom P = false) :
    body.anyAtom P = false ∧ c.anyAtom P = false := by
  simp only [Term.anyAtom, Value.anyAtom, Bool.or_eq_false_iff] at h; exact ⟨h.2.1.2.2, h.2.1.2.1.2⟩

mutual
theorem valsOk_refOk_iff : ∀ (t : Term), t.valsOk RefOk ↔ TermRefOk t
  | .val v => by
    have hs := valsOkSealed_of_refOk v
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, refOk_iff] at hs ⊢
    exact ⟨fun h => h.1, fun h => ⟨h, hs h⟩⟩
  | .assign _ u | .succ u | .ref u => by simp only [Term.valsOk, TermRefOk, Term.anyAtom]; exact valsOk_refOk_iff u
  | .letIn _ u w | .seq u w | .cong u w | .ascribe u w | .matchNat _ u w => by
    have := valsOk_refOk_iff u; have := valsOk_refOk_iff w
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .pi _ ds c => by
    have := valsOkList_refOk_iff ds; have := valsOk_refOk_iff c
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .fix _ _ ds c _ b => by
    have := valsOkList_refOk_iff ds; have := valsOk_refOk_iff c; have := valsOk_refOk_iff b
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .call f as _ => by
    have := valsOk_refOk_iff f; have := valsOkList_refOk_iff as
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .eq a b c | .id a b c => by
    have := valsOk_refOk_iff a; have := valsOk_refOk_iff b; have := valsOk_refOk_iff c
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .ctor _ _ _ ps as => by
    have := valsOkList_refOk_iff ps; have := valsOkList_refOk_iff as
    simp only [Term.valsOk, TermRefOk, Term.anyAtom, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
  | .prim _ as | .tind _ as => by
    have := valsOkList_refOk_iff as
    simp only [Term.valsOk, TermRefOk, Term.anyAtom] at *; exact this
  | .matchInd _ _ as => by
    have := valsOkArms_refOk_iff as
    simp only [Term.valsOk, TermRefOk, Term.anyAtom] at *; exact this
  | .place _ | .borrow _ | .const _ | .sort _ | .nat | .zero | .unit | .tt => by
    simp [Term.valsOk, TermRefOk, Term.anyAtom]

/-- Inside a clean sealed block's head (lead102: `valsOk` descends there): the atom walk descends into the closure. -/
theorem valsOkSealed_of_refOk : ∀ (v : Value), TermRefOk (.val v) → v.valsOkSealed RefOk
  | v, h => by
    rw [Value.valsOkSealed.eq_def]
    revert h
    split
    · rename_i c body rd
      intro h
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(valsOk_refOk_iff body).2 ⟨(anyAtom_sealedParts h.1).1, (anyAtom_sealedParts h.2.1).1,
            (anyAtom_sealedParts h.2.2.1).1, (anyAtom_sealedParts h.2.2.2).1⟩,
          (valsOk_refOk_iff c).2 ⟨(anyAtom_sealedParts h.1).2, (anyAtom_sealedParts h.2.1).2,
            (anyAtom_sealedParts h.2.2.1).2, (anyAtom_sealedParts h.2.2.2).2⟩⟩
    · intro; trivial

theorem valsOkList_refOk_iff : ∀ (ts : List Term), Term.valsOkList RefOk ts ↔
    (Term.anyAtomList refAtom ts = false ∧ Term.anyAtomList sensLoanAtom ts = false ∧
      Term.anyAtomList rdAtom ts = false ∧ Term.anyAtomList closAtom ts = false)
  | [] => by simp [Term.valsOkList, Term.anyAtomList]
  | t :: ts => by
    have := valsOk_refOk_iff t; have := valsOkList_refOk_iff ts
    simp only [Term.valsOkList, TermRefOk, Term.anyAtomList, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all

theorem valsOkArms_refOk_iff : ∀ (as : List (Hint × Term)), Term.valsOkArms RefOk as ↔
    (Term.anyAtomArms refAtom as = false ∧ Term.anyAtomArms sensLoanAtom as = false ∧
      Term.anyAtomArms rdAtom as = false ∧ Term.anyAtomArms closAtom as = false)
  | [] => by simp [Term.valsOkArms, Term.anyAtomArms]
  | (_, t) :: ts => by
    have := valsOk_refOk_iff t; have := valsOkArms_refOk_iff ts
    simp only [Term.valsOkArms, TermRefOk, Term.anyAtomArms, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
end

/-! ## An atom walk that finds nothing gives a per-value property (mc13) -/

mutual
theorem valsOk_of_anyAtom {P : Value → Bool} {Q : Value → Prop} (hQ : ∀ v, v.anyAtom P = false → Q v) :
    ∀ (t : Term), t.anyAtom P = false → t.valsOk Q
  | .val v, h => by simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact ⟨hQ v h, valsOkSealed_of_anyAtom hQ v h⟩
  | .assign _ u, h | .succ u, h | .ref u, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact valsOk_of_anyAtom hQ u h
  | .letIn _ u w, h | .seq u w, h | .cong u w, h | .ascribe u w, h | .matchNat _ u w, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOk_of_anyAtom hQ u h.1, valsOk_of_anyAtom hQ w h.2⟩
  | .pi _ ds c, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOkList_of_anyAtom hQ ds h.1, valsOk_of_anyAtom hQ c h.2⟩
  | .fix _ _ ds c _ b, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOkList_of_anyAtom hQ ds h.1.1, valsOk_of_anyAtom hQ c h.1.2, valsOk_of_anyAtom hQ b h.2⟩
  | .call f as _, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOk_of_anyAtom hQ f h.1, valsOkList_of_anyAtom hQ as h.2⟩
  | .eq a b c, h | .id a b c, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOk_of_anyAtom hQ a h.1.1, valsOk_of_anyAtom hQ b h.1.2, valsOk_of_anyAtom hQ c h.2⟩
  | .ctor _ _ _ ps as, h => by
    simp only [Term.valsOk, Term.anyAtom, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOkList_of_anyAtom hQ ps h.1, valsOkList_of_anyAtom hQ as h.2⟩
  | .prim _ as, h | .tind _ as, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact valsOkList_of_anyAtom hQ as h
  | .matchInd _ _ as, h => by
    simp only [Term.valsOk, Term.anyAtom] at h ⊢; exact valsOkArms_of_anyAtom hQ as h
  | .place _, _ | .borrow _, _ | .const _, _ | .sort _, _ | .nat, _ | .zero, _ | .unit, _ | .tt, _ => by
    simp [Term.valsOk]

/-- Inside a sealed block's head (lead102): the atom walk descends into the closure. -/
theorem valsOkSealed_of_anyAtom {P : Value → Bool} {Q : Value → Prop} (hQ : ∀ v, v.anyAtom P = false → Q v) :
    ∀ (v : Value), v.anyAtom P = false → v.valsOkSealed Q
  | v, h => by
    rw [Value.valsOkSealed.eq_def]
    revert h
    split
    · rename_i c body rd
      intro h
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
        have hp := anyAtom_sealedParts (P := P) h
        exact ⟨valsOk_of_anyAtom hQ body hp.1, valsOk_of_anyAtom hQ c hp.2⟩
    · intro; trivial

theorem valsOkList_of_anyAtom {P : Value → Bool} {Q : Value → Prop} (hQ : ∀ v, v.anyAtom P = false → Q v) :
    ∀ (ts : List Term), Term.anyAtomList P ts = false → Term.valsOkList Q ts
  | [], _ => by simp [Term.valsOkList]
  | t :: ts, h => by
    simp only [Term.valsOkList, Term.anyAtomList, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOk_of_anyAtom hQ t h.1, valsOkList_of_anyAtom hQ ts h.2⟩

theorem valsOkArms_of_anyAtom {P : Value → Bool} {Q : Value → Prop} (hQ : ∀ v, v.anyAtom P = false → Q v) :
    ∀ (as : List (Hint × Term)), Term.anyAtomArms P as = false → Term.valsOkArms Q as
  | [], _ => by simp [Term.valsOkArms]
  | (_, t) :: ts, h => by
    simp only [Term.valsOkArms, Term.anyAtomArms, Bool.or_eq_false_iff] at h ⊢
    exact ⟨valsOk_of_anyAtom hQ t h.1, valsOkArms_of_anyAtom hQ ts h.2⟩
end

/-- **The ATOM half of a clean term** (mc13, design (α)): unknowns below `n` and `RefOk` embedded values, what a
closure's, a Π-type's or a sealed program's `ValClean` asks of its code (`valClean_sealed`, `valClean_clo`,
`valClean_tPi`). `TermClean` adds the ROOT-SENSITIVE clause, no borrow below an embedded value's root, which is not
an atom walk (`termClean_split`). -/
def TermCleanA (n : Nat) (t : Term) : Prop := t.absBelow n ∧ t.valsOk RefOk

theorem termClean_split {n : Nat} {t : Term} :
    TermClean n t ↔ TermCleanA n t ∧ t.anyAtom Value.borrowBelowRoot = false := by
  unfold TermClean TermCleanA; exact and_assoc.symm

theorem TermClean.atoms {n : Nat} {t : Term} (h : TermClean n t) : TermCleanA n t := ⟨h.1, h.2.1⟩
theorem TermClean.bbr {n : Nat} {t : Term} (h : TermClean n t) : t.anyAtom Value.borrowBelowRoot = false := h.2.2

theorem _root_.Ochr.Term.valsOkList_iff {P : Value → Prop} : ∀ {ts : List Term},
    Term.valsOkList P ts ↔ ∀ t ∈ ts, t.valsOk P
  | [] => by simp [Term.valsOkList]
  | t :: ts => by rw [Term.valsOkList, List.forall_mem_cons, Term.valsOkList_iff]

theorem _root_.Ochr.Term.valsOkArms_iff {P : Value → Prop} : ∀ {as : List (Hint × Term)},
    Term.valsOkArms P as ↔ ∀ a ∈ as, a.2.valsOk P
  | [] => by simp [Term.valsOkArms]
  | (_, t) :: ts => by rw [Term.valsOkArms, List.forall_mem_cons, Term.valsOkArms_iff]

theorem termCleanA_iff {n : Nat} {t : Term} : TermCleanA n t ↔
    ((∀ σ, n ≤ σ → t.anyAtom (· == .abs σ) = false) ∧ t.anyAtom refAtom = false ∧ t.anyAtom sensLoanAtom = false ∧
      t.anyAtom rdAtom = false ∧ t.anyAtom closAtom = false) := by
  unfold TermCleanA Term.absBelow
  rw [valsOk_refOk_iff, TermRefOk]
  constructor
  · rintro ⟨ha, hr⟩
    refine ⟨fun σ hσ => ?_, hr⟩
    cases e : t.anyAtom (· == .abs σ)
    · rfl
    · exact absurd (ha σ e) (Nat.not_lt.2 hσ)
  · rintro ⟨ha, hr⟩
    refine ⟨fun σ hσ => Nat.lt_of_not_le fun hle => ?_, hr⟩
    rw [ha σ hle] at hσ; cases hσ

/-- A clean term, as six atom walks (mc13: the sixth, no part of an embedded value holds a borrow below its root). -/
theorem termClean_iff {n : Nat} {t : Term} : TermClean n t ↔
    ((∀ σ, n ≤ σ → t.anyAtom (· == .abs σ) = false) ∧ t.anyAtom refAtom = false ∧ t.anyAtom sensLoanAtom = false ∧
      t.anyAtom rdAtom = false ∧ t.anyAtom closAtom = false ∧ t.anyAtom Value.borrowBelowRoot = false) := by
  rw [termClean_split, termCleanA_iff]; simp only [and_assoc]


/-! ## The other constructors -/

section
variable {n : Nat}

/-- The four atom tests of a list, as "every element clean". -/
theorem valCleanList_iff : ∀ {ps : List Value}, (∀ p ∈ ps, ValClean n p) ↔
    ((∀ σ, n ≤ σ → Value.anyAtomList (· == .abs σ) ps = false) ∧ Value.anyAtomList refAtom ps = false ∧
      Value.anyAtomList sensLoanAtom ps = false ∧ Value.anyAtomList rdAtom ps = false ∧
      Value.anyAtomList closAtom ps = false)
  | [] => by simp [Value.anyAtomList]
  | p :: ps => by
    have ih := valCleanList_iff (ps := ps)
    rw [List.forall_mem_cons, ih, valClean_iff]
    simp only [Value.anyAtomList, Bool.or_eq_false_iff]
    constructor <;> intro h <;> simp_all [imp_and, forall_and]

theorem sensOkList_iff {ps : List Value} : (∀ p ∈ ps, SensOk n p) ↔
    ((∀ p ∈ ps, ValClean n p) ∧ ps.any Value.isRefV = false ∧ ps.any (·.anyAtom loanAtom) = false) := by
  simp only [SensOk, NoLoan, List.any_eq_false, Bool.not_eq_true]
  constructor
  · intro h; exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2.1, fun p hp => (h p hp).2.2⟩
  · rintro ⟨h1, h2, h3⟩ p hp; exact ⟨h1 p hp, h2 p hp, h3 p hp⟩

theorem valClean_tInd {k : String} {ps : List Value} : ValClean n (.tInd k ps) ↔ ∀ p ∈ ps, SensOk n p := by
  rw [sensOkList_iff, valCleanList_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, true_and]
  constructor <;> intro h <;> simp_all [imp_and, forall_and]

theorem valClean_ind {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} :
    ValClean n (.ind ty c h ps fs) ↔ (∀ p ∈ ps, SensOk n p) ∧ ∀ f ∈ fs, ValClean n f := by
  rw [sensOkList_iff, valCleanList_iff, valCleanList_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and]
  constructor <;> intro h <;> simp_all [imp_and, forall_and]

end

section
variable {n : Nat}

theorem valCleanRd_iff : ∀ {rd : List (DeclInfo × Value)}, (∀ e ∈ rd, ValClean n e.2) ↔
    ((∀ σ, n ≤ σ → Value.anyAtomRd (· == .abs σ) rd = false) ∧ Value.anyAtomRd refAtom rd = false ∧
      Value.anyAtomRd sensLoanAtom rd = false ∧ Value.anyAtomRd rdAtom rd = false ∧
      Value.anyAtomRd closAtom rd = false)
  | [] => by simp [Value.anyAtomRd]
  | (d, p) :: ps => by
    have ih := valCleanRd_iff (rd := ps)
    rw [List.forall_mem_cons, ih, valClean_iff]
    simp only [Value.anyAtomRd, Bool.or_eq_false_iff]
    constructor <;> intro h <;> simp_all [imp_and, forall_and]

theorem rdNoLoan_iff {rd : List (DeclInfo × Value)} :
    (rd.any fun e => e.2.anyAtom loanAtom) = false ↔ ∀ e ∈ rd, NoLoan e.2 := by
  simp [List.any_eq_false, NoLoan]

theorem valClean_tEq {A a b : Value} : ValClean n (.tEq A a b) ↔ SensOk n A ∧ SensOk n a ∧ SensOk n b := by
  simp only [SensOk, NoLoan, valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or,
    Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and]
  constructor <;> intro h <;> simp_all

theorem valClean_clo {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    ValClean n (.clo cs t rd) ↔ (∀ c ∈ cs, ValClean n c) ∧ TermCleanA n t ∧ (∀ e ∈ rd, ValClean n e.2) ∧
      (∀ e ∈ rd, NoLoan e.2) ∧ (∀ c ∈ cs, NoLoan c) ∧ t.anyAtom loanAtom = false := by
  rw [valCleanList_iff, termCleanA_iff, valCleanRd_iff, ← rdNoLoan_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and,
    List.any_eq_false, Bool.not_eq_true, Prod.forall, NoLoan, anyAtomList_false_iff, anyAtomRd_eq_any]
  simp only [and_assoc]
  constructor
  · rintro ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d0, d1, d2, d3, e1, e2, e3, f1, f2, f3⟩
    exact ⟨a1, b1, c1, d1, f1, a2, b2, c2, d2, f2, a3, b3, c3, d3, f3, d0, e1, e2⟩
  · rintro ⟨a1, b1, c1, d1, f1, a2, b2, c2, d2, f2, a3, b3, c3, d3, f3, d0, e1, e2⟩
    exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d0, d1, d2, d3, e1, e2, d0, f1, f2, f3⟩

theorem valClean_tPi {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    ValClean n (.tPi cs t rd) ↔ (∀ c ∈ cs, ValClean n c) ∧ TermCleanA n t ∧ (∀ e ∈ rd, ValClean n e.2) ∧
      (∀ e ∈ rd, NoLoan e.2) ∧ (∀ c ∈ cs, NoLoan c) ∧ t.anyAtom loanAtom = false := by
  rw [valCleanList_iff, termCleanA_iff, valCleanRd_iff, ← rdNoLoan_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and,
    List.any_eq_false, Bool.not_eq_true, Prod.forall, NoLoan, anyAtomList_false_iff, anyAtomRd_eq_any]
  simp only [and_assoc]
  constructor
  · rintro ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d0, d1, d2, d3, e1, e2, e3, f1, f2, f3⟩
    exact ⟨a1, b1, c1, d1, f1, a2, b2, c2, d2, f2, a3, b3, c3, d3, f3, d0, e1, e2⟩
  · rintro ⟨a1, b1, c1, d1, f1, a2, b2, c2, d2, f2, a3, b3, c3, d3, f3, d0, e1, e2⟩
    exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d0, d1, d2, d3, e1, e2, d0, f1, f2, f3⟩

theorem valClean_sealed {t : Term} : ValClean n (.sealed t) ↔ TermCleanA n t := by
  rw [termCleanA_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.false_or]
  simp only [BEq.beq, Value.beq, Bool.false_or]

theorem valClean_abs {σ : Nat} : ValClean n (.abs σ) ↔ σ < n := by
  rw [valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, Bool.or_false, and_true]
  simp only [BEq.beq, Value.beq]
  constructor
  · intro h; exact Nat.lt_of_not_le fun hle => by simpa using h σ hle
  · intro h σ' hσ'; simp; omega

/-- A value with no parts other than labels and names is clean (`⋆`, `⊥`, `0`, `()`, a loan, a sort, …). -/
theorem valClean_leaf {v : Value} (hv : v.anyAtom (fun a => match a with | .abs _ => true | _ => false) = false)
    (hr : v.anyAtom refAtom = false) (hs : v.anyAtom sensLoanAtom = false) (hd : v.anyAtom rdAtom = false)
    (hc : v.anyAtom closAtom = false) : ValClean n v :=
  valClean_iff.2 ⟨fun σ _ => anyAtom_false_of (fun a ha => by cases a <;> simp_all [BEq.beq, Value.beq]) hv, hr, hs, hd, hc⟩

end

/-! ## Terms, constructor by constructor (no term position is `&`-sensitive) -/

section
variable {n : Nat}

theorem termCleanAList_iff : ∀ {ts : List Term}, (∀ t ∈ ts, TermCleanA n t) ↔
    ((∀ σ, n ≤ σ → Term.anyAtomList (· == .abs σ) ts = false) ∧ Term.anyAtomList refAtom ts = false ∧
      Term.anyAtomList sensLoanAtom ts = false ∧ Term.anyAtomList rdAtom ts = false ∧
      Term.anyAtomList closAtom ts = false)
  | [] => by simp [Term.anyAtomList]
  | t :: ts => by
    have ih := termCleanAList_iff (ts := ts)
    rw [List.forall_mem_cons, ih, termCleanA_iff]
    simp only [Term.anyAtomList, Bool.or_eq_false_iff, imp_and, forall_and]
    constructor <;> intro h <;> simp_all

theorem termCleanList_iff : ∀ {ts : List Term}, (∀ t ∈ ts, TermClean n t) ↔
    ((∀ σ, n ≤ σ → Term.anyAtomList (· == .abs σ) ts = false) ∧ Term.anyAtomList refAtom ts = false ∧
      Term.anyAtomList sensLoanAtom ts = false ∧ Term.anyAtomList rdAtom ts = false ∧
      Term.anyAtomList closAtom ts = false ∧ Term.anyAtomList Value.borrowBelowRoot ts = false)
  | [] => by simp [Term.anyAtomList]
  | t :: ts => by
    have ih := termCleanList_iff (ts := ts)
    rw [List.forall_mem_cons, ih, termClean_iff]
    simp only [Term.anyAtomList, Bool.or_eq_false_iff, imp_and, forall_and]
    constructor <;> intro h <;> simp_all

theorem termCleanArms_iff : ∀ {as : List (Hint × Term)}, (∀ a ∈ as, TermClean n a.2) ↔
    ((∀ σ, n ≤ σ → Term.anyAtomArms (· == .abs σ) as = false) ∧ Term.anyAtomArms refAtom as = false ∧
      Term.anyAtomArms sensLoanAtom as = false ∧ Term.anyAtomArms rdAtom as = false ∧
      Term.anyAtomArms closAtom as = false ∧ Term.anyAtomArms Value.borrowBelowRoot as = false)
  | [] => by simp [Term.anyAtomArms]
  | (h, t) :: ts => by
    have ih := termCleanArms_iff (as := ts)
    rw [List.forall_mem_cons, ih, termClean_iff]
    simp only [Term.anyAtomArms, Bool.or_eq_false_iff, imp_and, forall_and]
    constructor <;> intro h <;> simp_all

theorem termClean_val {v : Value} : TermClean n (.val v) ↔ ValClean n v ∧ v.borrowBelowRoot = false := by
  rw [← anyAtom_bbr_iff]
  simp only [termClean_iff, valClean_iff, Term.anyAtom, Bool.or_eq_false_iff, imp_and, forall_and, and_assoc]
theorem termClean_one {C : Term → Term} (hC : ∀ P u, (C u).anyAtom P = u.anyAtom P) {u : Term} :
    TermClean n (C u) ↔ TermClean n u := by simp only [termClean_iff, hC]
theorem termClean_two {C : Term → Term → Term} (hC : ∀ P u w, (C u w).anyAtom P = (u.anyAtom P || w.anyAtom P))
    {u w : Term} : TermClean n (C u w) ↔ TermClean n u ∧ TermClean n w := by
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_three {C : Term → Term → Term → Term}
    (hC : ∀ P u v w, (C u v w).anyAtom P = (u.anyAtom P || v.anyAtom P || w.anyAtom P)) {u v w : Term} :
    TermClean n (C u v w) ↔ TermClean n u ∧ TermClean n v ∧ TermClean n w := by
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_list {C : List Term → Term} (hC : ∀ P ts, (C ts).anyAtom P = Term.anyAtomList P ts)
    {ts : List Term} : TermClean n (C ts) ↔ ∀ t ∈ ts, TermClean n t := by
  rw [termCleanList_iff, termClean_iff]; simp only [hC]
theorem termClean_list_one {C : List Term → Term → Term}
    (hC : ∀ P ts u, (C ts u).anyAtom P = (Term.anyAtomList P ts || u.anyAtom P)) {ts : List Term} {u : Term} :
    TermClean n (C ts u) ↔ (∀ t ∈ ts, TermClean n t) ∧ TermClean n u := by
  rw [termCleanList_iff]
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_one_list {C : Term → List Term → Term}
    (hC : ∀ P u ts, (C u ts).anyAtom P = (u.anyAtom P || Term.anyAtomList P ts)) {ts : List Term} {u : Term} :
    TermClean n (C u ts) ↔ TermClean n u ∧ ∀ t ∈ ts, TermClean n t := by
  rw [termCleanList_iff]
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_list_two {C : List Term → Term → Term → Term}
    (hC : ∀ P ts u w, (C ts u w).anyAtom P = (Term.anyAtomList P ts || u.anyAtom P || w.anyAtom P))
    {ts : List Term} {u w : Term} :
    TermClean n (C ts u w) ↔ (∀ t ∈ ts, TermClean n t) ∧ TermClean n u ∧ TermClean n w := by
  rw [termCleanList_iff]
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_list_list {C : List Term → List Term → Term}
    (hC : ∀ P ts us, (C ts us).anyAtom P = (Term.anyAtomList P ts || Term.anyAtomList P us)) {ts us : List Term} :
    TermClean n (C ts us) ↔ (∀ t ∈ ts, TermClean n t) ∧ ∀ t ∈ us, TermClean n t := by
  rw [termCleanList_iff, termCleanList_iff]
  simp only [termClean_iff, hC, Bool.or_eq_false_iff, imp_and, forall_and]; constructor <;> intro h <;> simp_all
theorem termClean_arms {C : List (Hint × Term) → Term} (hC : ∀ P as, (C as).anyAtom P = Term.anyAtomArms P as)
    {as : List (Hint × Term)} : TermClean n (C as) ↔ ∀ a ∈ as, TermClean n a.2 := by
  rw [termCleanArms_iff, termClean_iff]; simp only [hC]

end

end Ochr.Meaning.Steps.Form.Master
