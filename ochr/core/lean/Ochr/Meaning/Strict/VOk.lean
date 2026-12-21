import Ochr.Meaning.Strict.VOkDef
import Ochr.Meaning.Strict.Fund
import Ochr.Meaning.Strict.Typed

/-!
# A sound value (`VOk`) and a sound text (`TOk`) (lead116's design, adopted; lead117 in Lean)

ONE semantic invariant on values: what a value MEANS to the reference (`meanV`, `valT`, `runT`, the model) is what every
type read off it says, recursively, and every text the reference RUNS out of it embeds only sound values. It reads no
checker state. It is meant to replace `ValsP` (the fundamental lemma at `.val v`, which is PARTIAL correctness at the
reference's own type: a value whose `.val` always fails meets it vacuously, so it could not give the success or the
agreement the step facts need). Attacks on paper (17 December) found several named facts false because nothing said
where a value came from: a closure whose recorded Π is false of its code, a sealed program whose run fails or
disagrees with its text, a constructor value with wrong written parameters. `VOk` excludes each (per clause below).

`cl` is the CLOSED reading: an embedded value, a text's values, a temporary's content are read `cl = true`; a binding's
content `cl = false` (a strong update may leave a held record open, which `SGood` already reads as open membership).

What did not survive Lean, against the design (lead116 §1.2), recorded where it is decided:
- `SealedOk` asks membership in the run's OWN type `R`, not in a model function `SealedTextTyM` of the text (not
  defined; the agreement of the checker's text type with `R` is `SealedTypeAgree`'s, a separate lemma), and it is stated
  at EVERY hint (equivalent given `tailHintFree`, by `runT_hintIndep`; simpler to use).
- `CloOk` asks, beside the Π-membership, that the code's run in the captures' frame SUCCEED with a non-`err` member of
  its own type (`CloRunOk`): the design got that goodness from `fund_fix` and a good captures' frame, a lemma not in
  the tree; it is the reference's own strictness at [Close], so its establishment is the same. At a block head
  (no captures; untyped, and since lead126 typed too) `CloOk` asks `CloGood` (the code's run good where it succeeds), not `True`: that is what
  `VOk → ValsP` needs there, and it follows from `fund_fix` once the empty frame is shown good.
- `VOk → ValsP` is FALSE at a label (`borrow`, `loan`, `gloan`): `valT` of a label is the HINT, so `ValsP` asks the
  content good at EVERY hint. No definition admitting labels at the closed reading repairs that, and the design needs
  them there (a temporary holds a borrow, a sealed fill holds loans). `VOk_valsP` takes the top atom label-free, as
  every value embedded in a running term is (`EmbOk`'s `labelAtom`).
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

/-- `ValsP` at a constructor value (a copy of `Steps/SealRerunVals.lean`'s `valsP_ind`, which `Strict/` does not
import): the `.val` clause is strict there. -/
theorem valsP_ind_local {K : RunCtx} {ρ : Assignment} {φ : Future} (ty : String) (c : Nat) (hd : Hint)
    (ps fs : List Value) : ValsP K ρ φ (.ind ty c hd ps fs) := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (v := .ind ty c hd ps fs)] at h
  have hr := strictVal_some h
  simp only [strictVal] at h
  split at h
  · cases h
  · unfold SM.strictS at h
    simp only [pure] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := hr
      exact ⟨.inl ‹_›, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩
    · cases h

/-- A value whose top is no label (`EmbOk`'s `labelAtom` at the top). -/
def LabelFree : Value → Prop
  | .borrow .. | .loan _ | .gloan .. => False
  | _ => True

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- The `.val` run's result, taken apart (`strictVal_some`), with the type's label dropped. -/
private theorem valsP_of_good {v : Value} (hg : ∀ hint s s' r, strictVal K.dm.read v
    (meanV K ρ φ hint v, { valT K ρ φ hint v with label := none }) s = some (r, s') →
    GoodRes K.dm.read (meanV K ρ φ hint v, { valT K ρ φ hint v with label := none })) : ValsP K ρ φ v := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  have hg' := hg hint s s' r h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  exact ⟨hg', (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **A sound value meets `ValsP`** (lead117; PROVED): the fundamental lemma at `.val v`, for a sound value whose top is
no label, given the context. Hence a sound label-free text meets `valsOk ValsP` and `fund_all` applies to it. At a label
it is FALSE whatever the definition (`valT` of a label is the hint): see the module doc. -/
theorem VOk_valsP (hc : FundCtx K) : ∀ {v : Value}, VOk K ρ φ true v → LabelFree v → ValsP K ρ φ v
  | .zero, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl ⟨0, rfl⟩
  | .unit, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl ⟨(), rfl⟩
  | .bot, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inr (.inl rfl)
  | .gfn n, _, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact (hc.globals n).1
  | .abs σ, hv, _ => valsP_of_good fun _ _ _ _ _ => by rw [meanV]; exact .inl hv
  | .succ w, hv, _ => valsP_of_good fun hint _ _ _ _ => by
      have e : meanV K ρ φ hint (.succ w) = meanV K ρ φ (.plain TyM.nat) (.succ w) := by rw [meanV, meanV]
      rw [e]; exact .inl (hv.2 rfl)
  | .proof, _, _ | .tNat, _, _ | .tUnit, _, _ | .sort _, _, _ | .tRef _, _, _ | .tEq .., _, _ | .tInd .., _, _
  | .tPi .., _, _ | .sealed _, _, _ => valsP_of_tested rfl
  | .ind ty c hd ps fs, _, _ => valsP_ind_local ty c hd ps fs
  | .clo cs t rd, hv, _ => valsP_of_good fun hint s s' r h => by
      have hne : meanV K ρ φ hint (.clo cs t rd) ≠ .err := fun e => by
        simp only [strictVal] at h; rw [if_pos e] at h; cases h
      -- the code's run in the captures' frame, its value and type
      have key : ∃ (v : Sem) (R : TyS) (s₀ : SState), runT K ρ φ false (.plain TyM.err) t
          (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) = some ((v, R), s₀) ∧
          CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd) := by
        rw [meanV_clo'] at hne
        by_cases hcap : CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd)
        · rw [if_pos hcap] at hne
          cases hrun : runT K ρ φ false (.plain TyM.err) t
              (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) with
          | none => rw [hrun] at hne; exact absurd rfl hne
          | some x => obtain ⟨⟨v, R⟩, s₀⟩ := x; exact ⟨v, R, s₀, rfl, hcap⟩
        · rw [if_neg hcap] at hne; exact absurd rfl hne
      obtain ⟨v, R, s₀, hrun, hcap⟩ := key
      have hm : meanV K ρ φ hint (.clo cs t rd) = v := by rw [meanV_clo', if_pos hcap, hrun]
      have hT : valT K ρ φ hint (.clo cs t rd) = R := by simp only [valT, hrun]
      rw [hm, hT]
      rcases hv.2.2.2.2 with ⟨-, hgood⟩ | ⟨⟨-, v', R', s₁, hrun', -, hmem⟩, -⟩
      · exact hgood v R s₀ hrun
      · rw [hrun] at hrun'; cases hrun'; exact .inl hmem
  | .borrow .., _, hl | .loan _, _, hl | .gloan .., _, hl => hl.elim

end

/-! ### A closed-sound value is open-sound (lead140, 19 December: lead139's link L1) -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

mutual
/-- **The closed reading asks more than the open one** (lead140; PROVED): the two readings differ only at a successor
(closed: its meaning a number), at a constructor value of a declaration that is not `Prop`-sorted (closed: its fields
closed and `IndOk`; lead142: its parameters' typing `PsOk`, and at a `Prop`-sorted one everything, is asked at both),
and through a borrow or a static loan (the content at the same reading); no other kind's clause reads `cl`. Wherever a TEMPORARY (sound at the
closed reading, `Rel.vok`) moves into a BINDING or a place (asked the open reading): lead139's class 1 (`LetPushG` and
its variants, `LetLazyPushG`, `AssignWriteG`, `AssignLentProofC`, `DropValueG`'s write-back). -/
theorem vok_open : ∀ {v : Value}, VOk K ρ φ true v → VOk K ρ φ false v
  | .succ _, h => by simp only [VOk] at h ⊢; exact ⟨vok_open h.1, fun e => by cases e⟩
  | .borrow _ _, h => by simp only [VOk] at h ⊢; exact vok_open h
  | .gloan _ _, h => by simp only [VOk] at h ⊢; exact vok_open h
  | .ind ty _ _ _ _, h => by
    simp only [VOk] at h ⊢
    refine ⟨h.1, ?_, fun _ => h.2.2.1 rfl, h.2.2.2⟩
    cases hp : propInd K ty
    · rw [hp] at h; exact vokL_open h.2.1
    · rw [hp] at h; exact h.2.1
  | .zero, h | .unit, h | .tNat, h | .tUnit, h | .sort _, h | .bot, h | .proof, h | .loan _, h | .gfn _, h => h
  | .abs _, h | .tRef _, h | .tEq _ _ _, h | .tInd _ _, h | .tPi _ _ _, h | .clo _ _ _, h | .sealed _, h => h

/-- `vok_open` on every value of a list. -/
theorem vokL_open : ∀ {vs : List Value}, VOkL K ρ φ true vs → VOkL K ρ φ false vs
  | [], _ => trivial
  | _ :: _, h => ⟨vok_open h.1, vokL_open h.2⟩
end

end

end Ochr.Meaning.Strict
