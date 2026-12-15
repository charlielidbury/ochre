import Ochr.Meaning.RunPresInd

/-!
# The block's pop removes its frame keeping the run's invariant (lead98)

`popBlockFrame` (`Run.lean`) drops the frame's bindings, ends every live borrow made since the push or
held in the frame but the result's kept one, and then removes the frame (`dropBlockFrame`), re-parking
the kept borrow in a temporary of the frame below. This file proves the last step keeps `RInv`.

`RInv` (`Inv1`, `Inv2`, `ShapeAt`) reads meanings, holders, positions and the counter, never the sites
(`lent`), so the removal needs no fact about where borrows are lent (in particular not `endLabel`'s
relend, which the step's sites relation needs, not this). Its one hypothesis is that every live label
but the kept one has a holder below the top frame, which the pop's ends establish. The function-body
pop of `runT`'s `.fix` clause is no precedent: its state is discarded, and its proved lemmas
(`not_live_after_pop`, `ordered_after_pop`) are about the finals.
-/

namespace Ochr.Meaning

open SState

namespace SState

variable {L : Nat → Prop}

/-- The top frame removed with its holder entries (`dropBlockFrame`'s middle step). -/
def removeTop (s : SState) : SState :=
  { s with env := s.env.dropLast, shape := fun p => if p.frameOf = s.topIdx then none else s.shape p }

theorem lookup_removeTop (s : SState) (q : Pos) :
    s.removeTop.lookup q = if q.frameOf < s.topIdx then s.lookup q else none := by
  cases q with
  | bind f i =>
    simp only [removeTop, lookup, Pos.frameOf, List.getElem?_dropLast, topIdx]
    by_cases h : f < s.env.length - 1 <;> simp [h]
  | temp f i =>
    simp only [removeTop, lookup, Pos.frameOf, List.getElem?_dropLast, topIdx]
    by_cases h : f < s.env.length - 1 <;> simp [h]

theorem frameOf_lt_of_mem {s : SState} {q : Pos} (h : q ∈ s.positions) : q.frameOf < s.env.length := by
  rw [mem_positions] at h
  cases q with
  | bind f i =>
    simp only [lookup] at h
    cases e : s.env[f]? with
    | none => rw [e] at h; simp at h
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1
  | temp f i =>
    simp only [lookup] at h
    cases e : s.env[f]? with
    | none => rw [e] at h; simp at h
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1

theorem mem_positions_removeTop (s : SState) (q : Pos) :
    q ∈ s.removeTop.positions ↔ q ∈ s.positions ∧ q.frameOf < s.topIdx := by
  rw [mem_positions, mem_positions, lookup_removeTop]
  by_cases h : q.frameOf < s.topIdx <;> simp [h]

theorem valAt_removeTop (s : SState) {q : Pos} (h : q.frameOf < s.topIdx) :
    s.removeTop.valAt q = s.valAt q := by
  rw [valAt_eq, valAt_eq, lookup_removeTop, if_pos h]

theorem live_removeTop (s : SState) (y : Nat) :
    s.removeTop.Live y ↔ ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some y := by
  rw [live_iff]
  constructor
  · rintro ⟨p, hp, hs⟩
    obtain ⟨hp, hf⟩ := (mem_positions_removeTop s p).mp hp
    refine ⟨p, hp, hf, ?_⟩
    change (if p.frameOf = s.topIdx then none else s.shape p) = some y at hs
    rwa [if_neg (Nat.ne_of_lt hf)] at hs
  · rintro ⟨p, hp, hf, hs⟩
    refine ⟨p, (mem_positions_removeTop s p).mpr ⟨hp, hf⟩, ?_⟩
    change (if p.frameOf = s.topIdx then none else s.shape p) = some y
    rw [if_neg (Nat.ne_of_lt hf)]; exact hs

theorem removeTop_shapeAt {s : SState} (hsa : ShapeAt s) : ShapeAt s.removeTop := by
  intro p x hp
  change (if p.frameOf = s.topIdx then none else s.shape p) = some x at hp
  split at hp
  · cases hp
  · rename_i hne
    obtain ⟨h1, h2⟩ := hsa p x hp
    have hlt : p.frameOf < s.env.length := frameOf_lt_of_mem h1
    refine ⟨(mem_positions_removeTop s p).mpr ⟨h1, ?_⟩, h2⟩
    unfold topIdx at hne ⊢; omega

/-- **Removing the top frame keeps the invariant** when every live label has a holder below it; the
live labels are then the same. -/
theorem removeTop_rinv {s : SState} (h : RInv L s)
    (hno : ∀ x, s.Live x → ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some x) :
    RInv L s.removeTop ∧ ∀ y, s.removeTop.Live y ↔ s.Live y := by
  obtain ⟨h1, h2, hsa⟩ := h
  have hlive : ∀ y, s.removeTop.Live y ↔ s.Live y := fun y => by
    rw [live_removeTop]
    constructor
    · rintro ⟨p, hp, _, hs⟩; exact (live_iff s y).mpr ⟨p, hp, hs⟩
    · exact hno y
  refine ⟨⟨fun q => ?_, fun r x hr hs => ?_, removeTop_shapeAt hsa⟩, hlive⟩
  · by_cases hq : q.frameOf < s.topIdx
    · rw [valAt_removeTop s hq]
      exact (h1 q).mono fun y hy => hy.imp_right (hlive y).mpr
    · rw [valAt_of_not_mem _ _ (fun hm => hq ((mem_positions_removeTop s q).mp hm).2)]
      exact FT.const _ _
  · obtain ⟨hr', hf⟩ := (mem_positions_removeTop s r).mp hr
    change (if r.frameOf = s.topIdx then none else s.shape r) = some x at hs
    rw [if_neg (Nat.ne_of_lt hf)] at hs
    rw [valAt_removeTop s hf]
    exact (h2 r x hr' hs).mono fun y hy => by
      rcases hy with ⟨hL, hn⟩ | ⟨hy, hxy⟩
      · exact .inl ⟨hL, fun h' => hn ((hlive y).mp h')⟩
      · exact .inr ⟨(hlive y).mpr hy, hxy⟩

/-- Taking the holder of `l` away leaves every other label's holder entry as it was. -/
theorem takeLabel_shape_of_ne {s : SState} {l y : Nat} {p : Pos} (hs : s.shape p = some y) (hne : y ≠ l) :
    (s.takeLabel l).shape p = s.shape p := by
  unfold takeLabel
  cases e : s.holderOf l with
  | none => rfl
  | some r =>
    change (if p = r then none else s.shape p) = s.shape p
    split
    · rename_i hpr
      subst hpr
      exact absurd (Option.some.inj ((holderOf_spec e).2.symm.trans hs)) (fun h => hne h.symm)
    · rfl

end SState

/-- **The block's frame removal keeps the run's invariant** (`dropBlockFrame`, the last step of
`popBlockFrame`), and the live labels are the same: given that the frame is above frame 0, that the
kept label (if any) is live, and that every other live label has a holder below the top frame (what the
pop's ends leave). No fact about sites is used. -/
theorem dropBlockFrame_rinv {L : Nat → Prop} {s : SState} (h : SState.RInv L s) (r : Sem) (keep : Option Nat)
    (htop : 0 < s.topIdx)
    (hk : ∀ k, keep = some k → s.Live k)
    (hno : ∀ x, s.Live x → keep ≠ some x → ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some x) :
    SState.RInv L (dropBlockFrame r keep s) ∧ ∀ y, (dropBlockFrame r keep s).Live y ↔ s.Live y := by
  cases keep with
  | none =>
    have e : dropBlockFrame r none s = s.removeTop := rfl
    rw [e]
    exact removeTop_rinv h fun x hx => hno x hx (by simp)
  | some k =>
    have e : dropBlockFrame r (some k) s = (s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k := rfl
    rw [e]
    obtain ⟨h1, h2, hsa⟩ := h
    have hkl : s.Live k := hk k rfl
    have htop1 : (s.takeLabel k).topIdx = s.topIdx := topIdx_envLe (envLe_takeLabel s k)
    have hsat : ShapeAt (s.takeLabel k).removeTop := removeTop_shapeAt (takeLabel_shapeAt hsa k)
    have hne : (s.takeLabel k).removeTop.env ≠ [] := by
      intro he
      have h1' : ((s.takeLabel k).removeTop.env).length = (s.takeLabel k).env.length - 1 := List.length_dropLast
      rw [he, (envLe_takeLabel s k).1] at h1'
      unfold SState.topIdx at htop
      simp only [List.length_nil] at h1'
      omega
    have hliveT : ∀ y, (s.takeLabel k).removeTop.Live y → s.Live y := by
      intro y hy
      obtain ⟨p, hp, _, hs⟩ := (live_removeTop _ y).mp hy
      rw [takeLabel_positions] at hp
      exact (live_iff s y).mpr ⟨p, hp, takeLabel_shape_some hs⟩
    have hlive : ∀ y, ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k).Live y ↔ s.Live y := by
      intro y
      constructor
      · intro hy
        rcases live_pushTempShaped_new hsat hy with h' | rfl
        · exact hliveT y h'
        · exact hkl
      · intro hy
        by_cases ey : y = k
        · subst ey; exact live_pushTempShaped_self _ _ y hne
        · obtain ⟨p, hp, hf, hs⟩ := hno y hy (fun h' => ey (Option.some.inj h').symm)
          apply live_pushTempShaped_old
          rw [live_removeTop]
          refine ⟨p, by rw [takeLabel_positions]; exact hp, by rw [htop1]; exact hf, ?_⟩
          rw [takeLabel_shape_of_ne hs ey]; exact hs
    refine ⟨⟨fun q => ?_, fun r' x hr hs => ?_, ?_⟩, hlive⟩
    · -- (I1): a kept meaning (an old position below the top frame), or a constant
      rw [valAt_pushTempShaped]
      rcases valAt_pushTemp (s.takeLabel k).removeTop (fun _ => r) q with e1 | e1
      · rw [e1]
        by_cases hq : q.frameOf < (s.takeLabel k).topIdx
        · rw [valAt_removeTop _ hq]
          rcases takeLabel_valAt s k q with e2 | e2
          · rw [e2]; exact (h1 q).mono fun y hy => hy.imp_right (hlive y).mpr
          · rw [e2]; exact FT.const _ _
        · rw [valAt_of_not_mem _ _ (fun hm => hq ((mem_positions_removeTop _ q).mp hm).2)]
          exact FT.const _ _
      · rw [e1]; exact FT.const _ _
    · -- (I2): an old holder holds what it held in `s`; the re-parked one a constant
      by_cases hrT : r' ∈ (s.takeLabel k).removeTop.positions
      · rw [pushTempShaped_shape_old _ _ k hrT] at hs
        obtain ⟨hr1, hf⟩ := (mem_positions_removeTop _ r').mp hrT
        change (if r'.frameOf = (s.takeLabel k).topIdx then none else (s.takeLabel k).shape r') = some x at hs
        rw [if_neg (Nat.ne_of_lt hf)] at hs
        have hs' := takeLabel_shape_some hs
        have hrs : r' ∈ s.positions := by rw [← takeLabel_positions s k]; exact hr1
        have hvU : ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k).valAt r' = (s.takeLabel k).valAt r' := by
          rw [valAt_pushTempShaped, valAt_eq, lookup_pushTemp_old _ _ _ ((mem_positions _ _).mp hrT), ← valAt_eq,
            valAt_removeTop _ hf]
        rw [hvU]
        rcases takeLabel_valAt s k r' with e2 | e2
        · rw [e2]
          exact (h2 r' x hrs hs').mono fun y hy => by
            rcases hy with ⟨hL, hn⟩ | ⟨hy, hxy⟩
            · exact .inl ⟨hL, fun h' => hn ((hlive y).mp h')⟩
            · exact .inr ⟨(hlive y).mpr hy, hxy⟩
        · rw [e2]; exact FT.const _ _
      · rw [valAt_pushTempShaped]
        rcases valAt_pushTemp (s.takeLabel k).removeTop (fun _ => r) r' with e1 | e1
        · rw [e1, valAt_of_not_mem _ _ hrT]; exact FT.const _ _
        · rw [e1]; exact FT.const _ _
    · -- `ShapeAt`: the re-parked label is below the counter
      obtain ⟨q', _, hs'⟩ := (live_iff s k).mp hkl
      refine pushTempShaped_shapeAt hsat hne _ k ?_
      show k < (s.takeLabel k).nextLoan
      rw [(shapeSub_takeLabel s k).2]
      exact (hsa q' k hs').2

end Ochr.Meaning
