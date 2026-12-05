import Ochr.Meaning.Steps.Machine.Clean.Lend

/-!
# "Clean", constructor by constructor (mc3, 2026-12-06)

The leaves that BUILD values (`substV`, `renormV`, `mkEqM`, `ctorRefinement`, …) need "clean" of a value from "clean"
of its parts, and the parts from the whole. `ValClean` is four atom tests (`valClean_iff`); at each constructor the test
at its own atom is computed, so "clean" of `C(parts)` is "clean" of the parts plus, at a `&`-sensitive position (under
`&`, a parameter of an inductive type or of a constructor value, the type or a side of `Eq`), "not a borrow type and no
loan or mark" (`SensOk`), and in a recorded capture type "no loan or mark". A term is clean when every value it embeds is
(`termClean_iff`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- No loan and no mark anywhere (a sealed program's holes, captures and recorded types included). -/
def NoLoan (v : Value) : Prop := v.anyAtom loanAtom = false

/-- **Clean where a type is read**: clean, not a borrow type, no loan or mark. -/
def SensOk (n : Nat) (v : Value) : Prop := ValClean n v ∧ v.isRefV = false ∧ NoLoan v

theorem valClean_iff {n : Nat} {v : Value} : ValClean n v ↔
    ((∀ σ, n ≤ σ → v.anyAtom (· == .abs σ) = false) ∧ v.anyAtom refAtom = false ∧ v.anyAtom sensLoanAtom = false ∧
      v.anyAtom rdAtom = false) := by
  unfold ValClean RefOk
  rw [refMisplaced_eq_refAtom, loanMisplaced_eq, Bool.or_eq_false_iff]
  constructor
  · rintro ⟨ha, hr, hs, hd⟩
    refine ⟨fun σ hσ => ?_, hr, hs, hd⟩
    cases e : v.anyAtom (· == .abs σ)
    · rfl
    · exact absurd (ha σ e) (Nat.not_lt.2 hσ)
  · rintro ⟨ha, hr, hs, hd⟩
    refine ⟨fun σ hσ => Nat.lt_of_not_le fun hle => ?_, hr, hs, hd⟩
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
        rw [h.2 m] at h1; cases h1
      | gloan m w =>
        have h1 : Value.hasLoan m T = true := hq _ (by simp)
        rw [h.2 m] at h1; cases h1
      | _ => simp at ha

theorem tyClean_iff {n : Nat} {T : Value} : TyClean n T ↔ ValClean n T ∧ NoLoan T :=
  ⟨fun h => ⟨h.1, NoLoan.of_tyClean h⟩, fun ⟨h1, h2⟩ => ⟨h1, fun l => anyAtom_false_of
    (fun a ha => by cases a <;> simp_all [loanAtom]) h2⟩⟩

/-! ## Constructor by constructor -/

section
variable {n : Nat}

theorem valClean_succ {w : Value} : ValClean n (.succ w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem valClean_borrow {l : Nat} {w : Value} : ValClean n (.borrow l w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem valClean_gloan {l : Nat} {w : Value} : ValClean n (.gloan l w) ↔ ValClean n w := by
  simp only [valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or]
  simp [BEq.beq, Value.beq]

theorem sensOk_iff {v : Value} : SensOk n v ↔ ValClean n v ∧ v.isRefV = false ∧ v.anyAtom loanAtom = false := Iff.rfl

theorem valClean_tRef {A : Value} : ValClean n (.tRef A) ↔ SensOk n A := by
  simp only [sensOk_iff, NoLoan, valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom]
  simp [BEq.beq, Value.beq]
  constructor <;> intro h <;> simp_all

end

/-! ## A term is clean when every value it embeds is -/

theorem refOk_iff {v : Value} : RefOk v ↔
    (v.anyAtom refAtom = false ∧ v.anyAtom sensLoanAtom = false ∧ v.anyAtom rdAtom = false) := by
  unfold RefOk; rw [refMisplaced_eq_refAtom, loanMisplaced_eq, Bool.or_eq_false_iff]

/-- The three counter-free atom tests of a term at once. -/
def TermRefOk (t : Term) : Prop :=
  t.anyAtom refAtom = false ∧ t.anyAtom sensLoanAtom = false ∧ t.anyAtom rdAtom = false

mutual
theorem valsOk_refOk_iff : ∀ (t : Term), t.valsOk RefOk ↔ TermRefOk t
  | .val v => by simp only [Term.valsOk, TermRefOk, Term.anyAtom, refOk_iff]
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

theorem valsOkList_refOk_iff : ∀ (ts : List Term), Term.valsOkList RefOk ts ↔
    (Term.anyAtomList refAtom ts = false ∧ Term.anyAtomList sensLoanAtom ts = false ∧
      Term.anyAtomList rdAtom ts = false)
  | [] => by simp [Term.valsOkList, Term.anyAtomList]
  | t :: ts => by
    have := valsOk_refOk_iff t; have := valsOkList_refOk_iff ts
    simp only [Term.valsOkList, TermRefOk, Term.anyAtomList, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all

theorem valsOkArms_refOk_iff : ∀ (as : List (Hint × Term)), Term.valsOkArms RefOk as ↔
    (Term.anyAtomArms refAtom as = false ∧ Term.anyAtomArms sensLoanAtom as = false ∧
      Term.anyAtomArms rdAtom as = false)
  | [] => by simp [Term.valsOkArms, Term.anyAtomArms]
  | (_, t) :: ts => by
    have := valsOk_refOk_iff t; have := valsOkArms_refOk_iff ts
    simp only [Term.valsOkArms, TermRefOk, Term.anyAtomArms, Bool.or_eq_false_iff] at *
    constructor <;> intro h <;> simp_all
end

theorem termClean_iff {n : Nat} {t : Term} : TermClean n t ↔
    ((∀ σ, n ≤ σ → t.anyAtom (· == .abs σ) = false) ∧ t.anyAtom refAtom = false ∧ t.anyAtom sensLoanAtom = false ∧
      t.anyAtom rdAtom = false) := by
  unfold TermClean Term.absBelow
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

/-! ## The other constructors -/

section
variable {n : Nat}

/-- The four atom tests of a list, as "every element clean". -/
theorem valCleanList_iff : ∀ {ps : List Value}, (∀ p ∈ ps, ValClean n p) ↔
    ((∀ σ, n ≤ σ → Value.anyAtomList (· == .abs σ) ps = false) ∧ Value.anyAtomList refAtom ps = false ∧
      Value.anyAtomList sensLoanAtom ps = false ∧ Value.anyAtomList rdAtom ps = false)
  | [] => by simp [Value.anyAtomList]
  | p :: ps => by
    have ih := valCleanList_iff (ps := ps)
    rw [List.forall_mem_cons, ih, valClean_iff]
    simp only [Value.anyAtomList, Bool.or_eq_false_iff]
    constructor
    · rintro ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
      exact ⟨fun σ h => ⟨a1 σ h, b1 σ h⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
    · rintro ⟨h1, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
      exact ⟨⟨fun σ h => (h1 σ h).1, a2, a3, a4⟩, fun σ h => (h1 σ h).2, b2, b3, b4⟩

theorem sensOkList_iff {ps : List Value} : (∀ p ∈ ps, SensOk n p) ↔
    ((∀ p ∈ ps, ValClean n p) ∧ ps.any Value.isRefV = false ∧ ps.any (·.anyAtom loanAtom) = false) := by
  simp only [SensOk, NoLoan, List.any_eq_false, Bool.not_eq_true]
  constructor
  · intro h; exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2.1, fun p hp => (h p hp).2.2⟩
  · rintro ⟨h1, h2, h3⟩ p hp; exact ⟨h1 p hp, h2 p hp, h3 p hp⟩

theorem valClean_tInd {k : String} {ps : List Value} : ValClean n (.tInd k ps) ↔ ∀ p ∈ ps, SensOk n p := by
  rw [sensOkList_iff, valCleanList_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, true_and]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩; exact ⟨⟨h1, h3, h5, h6⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3, h5, h6⟩, h2, h4⟩; exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩

theorem valClean_ind {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} :
    ValClean n (.ind ty c h ps fs) ↔ (∀ p ∈ ps, SensOk n p) ∧ ∀ f ∈ fs, ValClean n f := by
  rw [sensOkList_iff, valCleanList_iff, valCleanList_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and]
  constructor
  · rintro ⟨h1, ⟨h2, h3, h3'⟩, ⟨h4, h5, h5'⟩, h6, h6'⟩
    exact ⟨⟨⟨fun σ hσ => (h1 σ hσ).1, h3, h5, h6⟩, h2, h4⟩, fun σ hσ => (h1 σ hσ).2, h3', h5', h6'⟩
  · rintro ⟨⟨⟨h1, h3, h5, h6⟩, h2, h4⟩, h1', h3', h5', h6'⟩
    exact ⟨fun σ hσ => ⟨h1 σ hσ, h1' σ hσ⟩, ⟨h2, h3, h3'⟩, ⟨h4, h5, h5'⟩, h6, h6'⟩

end

section
variable {n : Nat}

theorem valCleanRd_iff : ∀ {rd : List (DeclInfo × Value)}, (∀ e ∈ rd, ValClean n e.2) ↔
    ((∀ σ, n ≤ σ → Value.anyAtomRd (· == .abs σ) rd = false) ∧ Value.anyAtomRd refAtom rd = false ∧
      Value.anyAtomRd sensLoanAtom rd = false ∧ Value.anyAtomRd rdAtom rd = false)
  | [] => by simp [Value.anyAtomRd]
  | (d, p) :: ps => by
    have ih := valCleanRd_iff (rd := ps)
    rw [List.forall_mem_cons, ih, valClean_iff]
    simp only [Value.anyAtomRd, Bool.or_eq_false_iff]
    constructor
    · rintro ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
      exact ⟨fun σ h => ⟨a1 σ h, b1 σ h⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
    · rintro ⟨h1, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
      exact ⟨⟨fun σ h => (h1 σ h).1, a2, a3, a4⟩, fun σ h => (h1 σ h).2, b2, b3, b4⟩

theorem rdNoLoan_iff {rd : List (DeclInfo × Value)} :
    (rd.any fun e => e.2.anyAtom loanAtom) = false ↔ ∀ e ∈ rd, NoLoan e.2 := by
  simp [List.any_eq_false, NoLoan]

theorem valClean_tEq {A a b : Value} : ValClean n (.tEq A a b) ↔ SensOk n A ∧ SensOk n a ∧ SensOk n b := by
  simp only [SensOk, NoLoan, valClean_iff, Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or,
    Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and]
  constructor <;> intro h <;> simp_all

theorem valClean_clo {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    ValClean n (.clo cs t rd) ↔ (∀ c ∈ cs, ValClean n c) ∧ TermClean n t ∧ (∀ e ∈ rd, ValClean n e.2) ∧
      ∀ e ∈ rd, NoLoan e.2 := by
  rw [valCleanList_iff, termClean_iff, valCleanRd_iff, ← rdNoLoan_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and,
    List.any_eq_false, Bool.not_eq_true, Prod.forall]
  constructor <;> intro h
  · refine ⟨⟨fun x hx => h.1.1.1 x hx, h.2.1.1.1, h.2.2.1.1.1, h.2.2.2.2.1.1⟩,
      ⟨fun x hx => h.1.1.2 x hx, h.2.1.1.2, h.2.2.1.1.2, h.2.2.2.2.1.2⟩,
      ⟨fun x hx => h.1.2 x hx, h.2.1.2, h.2.2.1.2, h.2.2.2.2.2⟩, h.2.2.2.1⟩
  · exact ⟨⟨⟨h.1.1, h.2.1.1⟩, h.2.2.1.1⟩, ⟨⟨h.1.2.1, h.2.1.2.1⟩, h.2.2.1.2.1⟩,
      ⟨⟨h.1.2.2.1, h.2.1.2.2.1⟩, h.2.2.1.2.2.1⟩, h.2.2.2, ⟨h.1.2.2.2, h.2.1.2.2.2⟩, h.2.2.1.2.2.2⟩

theorem valClean_tPi {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    ValClean n (.tPi cs t rd) ↔ (∀ c ∈ cs, ValClean n c) ∧ TermClean n t ∧ (∀ e ∈ rd, ValClean n e.2) ∧
      ∀ e ∈ rd, NoLoan e.2 := by
  rw [valCleanList_iff, termClean_iff, valCleanRd_iff, ← rdNoLoan_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or, Bool.or_eq_false_iff]
  simp only [BEq.beq, Value.beq, Bool.false_or, Bool.or_eq_false_iff, true_and, imp_and, forall_and,
    List.any_eq_false, Bool.not_eq_true, Prod.forall]
  constructor <;> intro h
  · refine ⟨⟨fun x hx => h.1.1.1 x hx, h.2.1.1.1, h.2.2.1.1.1, h.2.2.2.2.1.1⟩,
      ⟨fun x hx => h.1.1.2 x hx, h.2.1.1.2, h.2.2.1.1.2, h.2.2.2.2.1.2⟩,
      ⟨fun x hx => h.1.2 x hx, h.2.1.2, h.2.2.1.2, h.2.2.2.2.2⟩, h.2.2.2.1⟩
  · exact ⟨⟨⟨h.1.1, h.2.1.1⟩, h.2.2.1.1⟩, ⟨⟨h.1.2.1, h.2.1.2.1⟩, h.2.2.1.2.1⟩,
      ⟨⟨h.1.2.2.1, h.2.1.2.2.1⟩, h.2.2.1.2.2.1⟩, h.2.2.2, ⟨h.1.2.2.2, h.2.1.2.2.2⟩, h.2.2.1.2.2.2⟩

theorem valClean_sealed {t : Term} : ValClean n (.sealed t) ↔ TermClean n t := by
  rw [termClean_iff, valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.false_or]
  simp only [BEq.beq, Value.beq, Bool.false_or]

theorem valClean_abs {σ : Nat} : ValClean n (.abs σ) ↔ σ < n := by
  rw [valClean_iff]
  simp only [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, Bool.or_false, and_true]
  simp only [BEq.beq, Value.beq]
  constructor
  · intro h; exact Nat.lt_of_not_le fun hle => by simpa using h σ hle
  · intro h σ' hσ'; simp; omega

/-- A value with no parts other than labels and names is clean (`⋆`, `⊥`, `0`, `()`, a loan, a sort, …). -/
theorem valClean_leaf {v : Value} (hv : v.anyAtom (fun a => match a with | .abs _ => true | _ => false) = false)
    (hr : v.anyAtom refAtom = false) (hs : v.anyAtom sensLoanAtom = false) (hd : v.anyAtom rdAtom = false) :
    ValClean n v :=
  valClean_iff.2 ⟨fun σ _ => anyAtom_false_of (fun a ha => by cases a <;> simp_all [BEq.beq, Value.beq]) hv, hr, hs, hd⟩

end

/-! ## Terms, constructor by constructor (no term position is `&`-sensitive) -/

section
variable {n : Nat}

theorem termCleanList_iff : ∀ {ts : List Term}, (∀ t ∈ ts, TermClean n t) ↔
    ((∀ σ, n ≤ σ → Term.anyAtomList (· == .abs σ) ts = false) ∧ Term.anyAtomList refAtom ts = false ∧
      Term.anyAtomList sensLoanAtom ts = false ∧ Term.anyAtomList rdAtom ts = false)
  | [] => by simp [Term.anyAtomList]
  | t :: ts => by
    have ih := termCleanList_iff (ts := ts)
    rw [List.forall_mem_cons, ih, termClean_iff]
    simp only [Term.anyAtomList, Bool.or_eq_false_iff, imp_and, forall_and]
    constructor <;> intro h <;> simp_all

theorem termCleanArms_iff : ∀ {as : List (Hint × Term)}, (∀ a ∈ as, TermClean n a.2) ↔
    ((∀ σ, n ≤ σ → Term.anyAtomArms (· == .abs σ) as = false) ∧ Term.anyAtomArms refAtom as = false ∧
      Term.anyAtomArms sensLoanAtom as = false ∧ Term.anyAtomArms rdAtom as = false)
  | [] => by simp [Term.anyAtomArms]
  | (h, t) :: ts => by
    have ih := termCleanArms_iff (as := ts)
    rw [List.forall_mem_cons, ih, termClean_iff]
    simp only [Term.anyAtomArms, Bool.or_eq_false_iff, imp_and, forall_and]
    constructor <;> intro h <;> simp_all

theorem termClean_val {v : Value} : TermClean n (.val v) ↔ ValClean n v := by simp only [termClean_iff, termCleanList_iff, valClean_iff, Term.anyAtom, Bool.or_eq_false_iff, imp_and, forall_and]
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
