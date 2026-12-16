import Ochr.Meaning.RunOrd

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

/-! ## The pop's ends establish `dropBlockFrame_rinv`'s hypotheses (lead101)

The ends are the live labels a predicate `P` picks (`popBlockFrame`: made since the push or held in the
top frame, but the kept one). `liveLabels` lists a label once per holder, so ending the picked list
leaves no holder of a picked label (the counting of `not_live_after_pop`); an end clears only its own
label's holder (`endAt_shape`), so every label not picked keeps all its holders. -/

namespace SState

/-- Ending the labels `P` picks leaves none of them live (one end per holder). -/
theorem not_live_foldl_filter (s : SState) (P : Nat → Bool) {z : Nat} (hz : P z = true) :
    ¬ ((s.liveLabels.filter P).foldl endLabel s).Live z := by
  rw [live_iff_holders]
  have h := holders_foldl_endLabel z (s.liveLabels.filter P) s
  rw [count_filter_of hz, count_liveLabels] at h
  omega

/-- An end leaves every other label's holders where they were. -/
theorem endLabel_shape_of_ne {s : SState} {l x : Nat} {p : Pos} (hs : s.shape p = some x) (hne : x ≠ l) :
    (s.endLabel l).shape p = some x := by
  cases e : s.holderOf l with
  | none => rw [endLabel_of_none e]; exact hs
  | some r =>
    rw [endLabel_eq e, endAt_shape]
    have hpr : p ≠ r := fun h => hne (Option.some.inj (hs.symm.trans (h ▸ (holderOf_spec e).2)))
    simp only [hpr, if_false]; exact hs

theorem foldl_endLabel_shape_of_not_mem {p : Pos} {x : Nat} :
    ∀ (ls : List Nat) {s : SState}, s.shape p = some x → x ∉ ls → (ls.foldl endLabel s).shape p = some x
  | [], _, hs, _ => hs
  | l :: ls, _, hs, hx => by
    simp only [List.foldl_cons]
    exact foldl_endLabel_shape_of_not_mem ls (endLabel_shape_of_ne hs fun h => hx (h ▸ List.mem_cons_self))
      fun h => hx (List.mem_cons_of_mem _ h)

theorem live_of_foldl_endLabel {y : Nat} : ∀ (ls : List Nat) {s : SState}, (ls.foldl endLabel s).Live y → s.Live y
  | [], _, h => h
  | l :: ls, s, h => by
    simp only [List.foldl_cons] at h
    have h' := live_of_foldl_endLabel ls h
    cases e : s.holderOf l with
    | none => rw [endLabel_of_none e] at h'; exact h'
    | some r => rw [endLabel_eq e] at h'; exact endAt_live h'

/-- **The pop's ends establish `dropBlockFrame_rinv`'s hypotheses**: ending the live labels `P` picks keeps the kept
label live (`P` does not pick it) and leaves every other live label held below the top frame (a label `P` does not
pick has its holder below the top frame: `hP`). -/
theorem ends_hno (s : SState) (P : Nat → Bool) (keep : Option Nat)
    (hk : ∀ k, keep = some k → s.Live k ∧ P k = false)
    (hP : ∀ x h, P x = false → keep ≠ some x → s.holderOf x = some h → h.frameOf ≠ s.topIdx) :
    (∀ k, keep = some k → ((s.liveLabels.filter P).foldl endLabel s).Live k) ∧
    (∀ x, ((s.liveLabels.filter P).foldl endLabel s).Live x → keep ≠ some x →
      ∃ p ∈ ((s.liveLabels.filter P).foldl endLabel s).positions, p.frameOf < s.topIdx ∧
        ((s.liveLabels.filter P).foldl endLabel s).shape p = some x) := by
  have hnm : ∀ x, P x = false → x ∉ s.liveLabels.filter P := fun x hx hm => by
    rw [List.mem_filter] at hm; rw [hm.2] at hx; cases hx
  refine ⟨fun k hk' => ?_, fun x hx hkx => ?_⟩
  · obtain ⟨hl, hPk⟩ := hk k hk'
    obtain ⟨h, hh⟩ := holderOf_of_live hl
    obtain ⟨hpos, hs⟩ := holderOf_spec hh
    refine live_of_shape (by rw [foldl_endLabel_positions]; exact hpos) ?_
    exact foldl_endLabel_shape_of_not_mem _ hs (hnm k hPk)
  · cases hPx : P x with
    | true => exact absurd hx (not_live_foldl_filter s P hPx)
    | false =>
      obtain ⟨h, hh⟩ := holderOf_of_live (live_of_foldl_endLabel _ hx)
      obtain ⟨hpos, hs⟩ := holderOf_spec hh
      have hne := hP x h hPx hkx hh
      have hlt := frameOf_lt_of_mem hpos
      refine ⟨h, by rw [foldl_endLabel_positions]; exact hpos, ?_, foldl_endLabel_shape_of_not_mem _ hs (hnm x hPx)⟩
      unfold topIdx at hne ⊢; omega

/-- A label live or unread can be taken out of `L`: the invariant holds without it (lead101; the block's call
reads its arguments' labels so, `runT_rinvG` at the smaller `L`). -/
theorem rinv_erase {L : Nat → Prop} {s : SState} (hi : RInv L s) {y : Nat} (hy : s.Live y ∨ ∀ q, Indep y (s.valAt q)) :
    RInv (fun z => L z ∧ z ≠ y) s := by
  obtain ⟨h1, h2, hsa⟩ := hi
  refine ⟨fun q => ?_, fun r x hr hs => ?_, hsa⟩
  · rcases hy with hl | hu
    · exact (h1 q).mono fun z hz => by
        by_cases e : z = y
        · subst e; exact .inr hl
        · exact hz.imp_left fun h => ⟨h, e⟩
    · exact ((h1 q).remove (hu q)).mono fun z ⟨hz, e⟩ => hz.imp_left fun h => ⟨h, e⟩
  · rcases hy with hl | hu
    · exact (h2 r x hr hs).mono fun z hz => by
        rcases hz with ⟨hL, hn⟩ | h'
        · by_cases e : z = y
          · subst e; exact absurd hl hn
          · exact .inl ⟨⟨hL, e⟩, hn⟩
        · exact .inr h'
    · exact ((h2 r x hr hs).remove (hu r)).mono fun z ⟨hz, e⟩ => hz.imp_left fun ⟨h, h'⟩ => ⟨⟨h, e⟩, h'⟩

/-- Without `y` in `L`, a label below the counter is live or unread. -/
theorem lou1_of_rinv_erase {L : Nat → Prop} {s : SState} {y : Nat} (hi : RInv (fun z => L z ∧ z ≠ y) s)
    (hn : y < s.nextLoan) : (s.Live y ∨ ∀ q, Indep y (s.valAt q)) ∧ y < s.nextLoan := by
  refine ⟨?_, hn⟩
  by_cases hl : s.Live y
  · exact .inl hl
  · exact .inr fun q => (hi.1 q).indep fun h => h.elim (fun h => h.2 rfl) hl

end SState

namespace SState

/-! ## The block's frame pushed (lead101) -/

/-- The frames below `n` keep their bindings and gain temporaries (`EnvLe` below a frame index). -/
def EnvBelow (n : Nat) (s s' : SState) : Prop :=
  ∀ f fr, f < n → s.env[f]? = some fr →
    ∃ fr' : SFrame, s'.env[f]? = some fr' ∧ fr'.binds.length = fr.binds.length ∧ fr.temps.length ≤ fr'.temps.length

theorem EnvBelow.refl (n : Nat) (s : SState) : EnvBelow n s s := fun _ fr _ h => ⟨fr, h, rfl, Nat.le_refl _⟩

theorem EnvBelow.trans {n : Nat} {a b c : SState} (h₁ : EnvBelow n a b) (h₂ : EnvBelow n b c) : EnvBelow n a c :=
  fun f fr hf h => by
    obtain ⟨fr', h', hb, ht⟩ := h₁ f fr hf h
    obtain ⟨fr'', h'', hb', ht'⟩ := h₂ f fr' hf h'
    exact ⟨fr'', h'', hb'.trans hb, Nat.le_trans ht ht'⟩

theorem EnvBelow.mono {n m : Nat} {a b : SState} (h : EnvBelow n a b) (hm : m ≤ n) : EnvBelow m a b :=
  fun f fr hf => h f fr (Nat.lt_of_lt_of_le hf hm)

theorem _root_.Ochr.Meaning.EnvLe.below {s s' : SState} (h : EnvLe s s') (n : Nat) : EnvBelow n s s' :=
  fun f fr _ hf => h.2 f fr hf

theorem _root_.Ochr.Meaning.EnvPush.below {s s' : SState} (h : EnvPush s s') : EnvBelow s.topIdx s s' :=
  fun f fr hf h' => by
    obtain ⟨fr', h1, hb, ht⟩ := h.2 f fr h'
    refine ⟨fr', h1, ?_, ht⟩
    rw [hb, if_neg (Nat.ne_of_lt hf)]; rfl

/-- Frames below the length, and the length itself, are all of `EnvLe`. -/
theorem envLe_of_below {s s' : SState} (h : EnvBelow s.env.length s s') (hl : s'.env.length = s.env.length) :
    EnvLe s s' :=
  ⟨hl, fun f fr hf => h f fr (List.getElem?_eq_some_iff.mp hf).1 hf⟩

theorem lookup_pushFrameB (s : SState) (q : Pos) : s.pushFrame.lookup q = s.lookup q := by
  have key : ∀ f, f < s.env.length ∨ (s.env ++ [({} : SFrame)])[f]? = some {} ∧ s.env[f]? = none ∨
      ((s.env ++ [({} : SFrame)])[f]? = none ∧ s.env[f]? = none) := by
    intro f
    by_cases h : f < s.env.length
    · exact .inl h
    · right
      by_cases e : f = s.env.length
      · subst e; left; simp
      · right; constructor
        · rw [List.getElem?_eq_none]; simp; omega
        · rw [List.getElem?_eq_none]; omega
  cases q with
  | bind f i =>
    simp only [lookup, pushFrame]
    rcases key f with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [List.getElem?_append_left h]
    · rw [h1, h2]; rfl
    · rw [h1, h2]
  | temp f i =>
    simp only [lookup, pushFrame]
    rcases key f with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [List.getElem?_append_left h]
    · rw [h1, h2]; rfl
    · rw [h1, h2]

theorem mem_positions_pushFrameB (s : SState) (q : Pos) : q ∈ s.pushFrame.positions ↔ q ∈ s.positions := by
  rw [mem_positions, mem_positions, lookup_pushFrameB]

theorem valAt_pushFrameB (s : SState) (q : Pos) : s.pushFrame.valAt q = s.valAt q := by
  rw [valAt_eq, valAt_eq, lookup_pushFrameB]

theorem live_pushFrameB (s : SState) (y : Nat) : s.pushFrame.Live y ↔ s.Live y := by
  rw [live_iff, live_iff]
  exact ⟨fun ⟨p, hp, hs⟩ => ⟨p, (mem_positions_pushFrameB s p).mp hp, hs⟩,
    fun ⟨p, hp, hs⟩ => ⟨p, (mem_positions_pushFrameB s p).mpr hp, hs⟩⟩

theorem rinv_pushFrameB {L : Nat → Prop} {s : SState} (h : RInv L s) : RInv L s.pushFrame := by
  obtain ⟨h1, h2, hsa⟩ := h
  refine ⟨fun q => ?_, fun r x hr hs => ?_, fun p x hp => ?_⟩
  · rw [valAt_pushFrameB]; exact (h1 q).mono fun y hy => hy.imp_right (live_pushFrameB s y).mpr
  · rw [valAt_pushFrameB]
    exact (h2 r x ((mem_positions_pushFrameB s r).mp hr) hs).mono fun y hy => by
      rcases hy with ⟨hL, hn⟩ | ⟨hl, hxy⟩
      · exact .inl ⟨hL, fun h' => hn ((live_pushFrameB s y).mp h')⟩
      · exact .inr ⟨(live_pushFrameB s y).mpr hl, hxy⟩
  · obtain ⟨h1, h2⟩ := hsa p x hp
    exact ⟨(mem_positions_pushFrameB s p).mpr h1, h2⟩

theorem ordKeep_pushFrame {L : Nat → Prop} (s : SState) : OrdKeep L s s.pushFrame :=
  ⟨Nat.le_refl _, fun _ c _ _ _ ho => by
    rw [valAt_pushFrameB]
    exact ho.mono fun y hy => by
      rcases hy with ⟨hL, hn⟩ | ⟨hl, hxy⟩
      · exact .inl ⟨hL, fun h' => hn ((live_pushFrameB s y).mp h')⟩
      · exact .inr ⟨(live_pushFrameB s y).mpr hl, hxy⟩⟩

theorem envBelow_pushFrame (n : Nat) (s : SState) : EnvBelow n s s.pushFrame := fun f fr _ h =>
  ⟨fr, by simp only [pushFrame]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h,
    rfl, Nat.le_refl _⟩

end SState

namespace SState

/-! ## The parameters bound (lead101) -/

theorem nextLoan_pushBindShaped' (s : SState) (b : SBinding) : (pushBindShaped s b).nextLoan = s.nextLoan := by
  unfold pushBindShaped
  split
  · dsimp only; split <;> exact (shapeSub_takeLabel s _).2
  · rfl

theorem valAt_pushBindShaped_cases (s : SState) (b : SBinding) (q : Pos) :
    (pushBindShaped s b).valAt q = s.valAt q ∨ (pushBindShaped s b).valAt q = (fun _ => .moved) ∨
      (pushBindShaped s b).valAt q = b.val := by
  unfold pushBindShaped
  cases b.ty.label with
  | none =>
    rcases valAt_pushBind s b q with e | e
    · exact .inl e
    · exact .inr (.inr e)
  | some l =>
    dsimp only
    have key : ((s.takeLabel l).pushBind b).valAt q = s.valAt q ∨
        ((s.takeLabel l).pushBind b).valAt q = (fun _ => .moved) ∨ ((s.takeLabel l).pushBind b).valAt q = b.val := by
      rcases valAt_pushBind (s.takeLabel l) b q with e | e
      · rw [e]
        rcases takeLabel_valAt s l q with e' | e'
        · exact .inl e'
        · exact .inr (.inl e')
      · exact .inr (.inr e)
    split
    · exact key
    · exact key

/-- Binding a parameter keeps every label live or unread. -/
theorem lou1_pushBindShaped {s : SState} (hsa : ShapeAt s) (hne : s.env ≠ []) (b : SBinding) (c : Sem)
    (hb : b.val = fun _ => c) {y : Nat} (hy : (s.Live y ∨ ∀ q, Indep y (s.valAt q)) ∧ y < s.nextLoan) :
    ((pushBindShaped s b).Live y ∨ ∀ q, Indep y ((pushBindShaped s b).valAt q)) ∧ y < (pushBindShaped s b).nextLoan := by
  refine ⟨?_, by rw [nextLoan_pushBindShaped']; exact hy.2⟩
  rcases hy.1 with hl | hu
  · exact .inl ((live_pushBindShaped hsa b hne y).mpr (.inl hl))
  · right
    intro q
    rcases valAt_pushBindShaped_cases s b q with e | e | e
    · rw [e]; exact hu q
    · rw [e]; intro _ _; rfl
    · rw [e, hb]; intro _ _; rfl

theorem env_ne_of_envPush {s s' : SState} (h : EnvPush s s') (hne : s.env ≠ []) : s'.env ≠ [] := by
  intro he; apply hne; rw [← List.length_eq_zero_iff, ← h.1, he]; rfl

/-- **The parameters bound one by one** (`pushBlockFrame`'s fold): each a holder of its argument's label, which is
live or unread when bound. -/
theorem foldl_pushBindShaped_props {L : Nat → Prop} : ∀ (bl : List SBinding) {s : SState}, RInv L s → s.env ≠ [] →
    (∀ b ∈ bl, ∃ c, b.val = fun _ => c) →
    (∀ b ∈ bl, ∀ y, b.ty.label = some y → (s.Live y ∨ ∀ q, Indep y (s.valAt q)) ∧ y < s.nextLoan) →
    RInv L (bl.foldl pushBindShaped s) ∧ OrdKeep L s (bl.foldl pushBindShaped s) ∧
      (bl.foldl pushBindShaped s).env.length = s.env.length ∧ EnvBelow s.topIdx s (bl.foldl pushBindShaped s) ∧
      (∀ q ∈ s.positions, q ∈ (bl.foldl pushBindShaped s).positions) ∧
      (bl.foldl pushBindShaped s).nextLoan = s.nextLoan
  | [], s, hi, _, _, _ => ⟨hi, OrdKeep.refl _, rfl, EnvBelow.refl _ _, fun _ h => h, rfl⟩
  | b :: bl, s, hi, hne, hc, hy => by
    simp only [List.foldl_cons]
    obtain ⟨c, hbc⟩ := hc b List.mem_cons_self
    have hl : ∀ l, b.ty.label = some l → (s.Live l ∨ ∀ q, Indep l (s.valAt q)) ∧ l < s.nextLoan :=
      fun l hl => hy b List.mem_cons_self l hl
    have hi₁ := pushBindShaped_rinv hi b c hbc fun l h => ⟨(hl l h).1.imp_right .inr, (hl l h).2⟩
    have o₁ := ordKeep_pushBindShaped hi b hl
    have e₁ := envPush_pushBindShaped s b
    have ht : (pushBindShaped s b).topIdx = s.topIdx := by unfold topIdx; rw [e₁.1]
    obtain ⟨hi₂, o₂, l₂, e₂, p₂, n₂⟩ := foldl_pushBindShaped_props bl hi₁ (env_ne_of_envPush e₁ hne)
      (fun b' hb' => hc b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' y hy' => lou1_pushBindShaped hi.2.2 hne b c hbc (hy b' (List.mem_cons_of_mem _ hb') y hy'))
    refine ⟨hi₂, o₁.trans' (fun q hq => mem_positions_pushBindShaped b hq) (Nat.le_of_eq ht.symm) o₂,
      l₂.trans e₁.1, e₁.below.trans (ht ▸ e₂), fun q hq => p₂ q (mem_positions_pushBindShaped b hq),
      n₂.trans (nextLoan_pushBindShaped' s b)⟩

end SState

namespace SState

/-! ## The frame removed: what it keeps below the top frame (lead101) -/

theorem dropBlockFrame_eq (r : Sem) (keep : Option Nat) (s : SState) :
    dropBlockFrame r keep s = match keep with
      | some k => (s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k
      | none => s.removeTop := by
  cases keep <;> rfl

theorem envBelow_removeTop (s : SState) : EnvBelow s.topIdx s s.removeTop := fun f fr hf h => by
  refine ⟨fr, ?_, rfl, Nat.le_refl _⟩
  simp only [removeTop, List.getElem?_dropLast]
  unfold topIdx at hf
  rw [if_pos hf]; exact h

theorem dropBlockFrame_env (r : Sem) (keep : Option Nat) (s : SState) :
    (dropBlockFrame r keep s).env.length = s.env.length - 1 ∧ EnvBelow s.topIdx s (dropBlockFrame r keep s) := by
  rw [dropBlockFrame_eq]
  cases keep with
  | none => exact ⟨by simp [removeTop], envBelow_removeTop s⟩
  | some k =>
    have e1 := envLe_takeLabel s k
    have ht : (s.takeLabel k).topIdx = s.topIdx := topIdx_envLe e1
    have e3 := envLe_pushTempShaped (s.takeLabel k).removeTop (fun _ => r) k
    refine ⟨by rw [e3.1]; simp [removeTop, e1.1], ?_⟩
    exact (e1.below _).trans ((ht ▸ envBelow_removeTop (s.takeLabel k)).trans (e3.below _))

theorem nextLoan_dropBlockFrame (r : Sem) (keep : Option Nat) (s : SState) :
    (dropBlockFrame r keep s).nextLoan = s.nextLoan := by
  rw [dropBlockFrame_eq]
  cases keep with
  | none => rfl
  | some k => rw [nextLoan_pushTempShaped]; exact (shapeSub_takeLabel s k).2

theorem mem_positions_dropBlockFrame (r : Sem) (keep : Option Nat) {s : SState} {q : Pos} (hq : q ∈ s.positions)
    (hf : q.frameOf < s.topIdx) : q ∈ (dropBlockFrame r keep s).positions := by
  rw [dropBlockFrame_eq]
  cases keep with
  | none => exact (mem_positions_removeTop s q).mpr ⟨hq, hf⟩
  | some k =>
    have ht : (s.takeLabel k).topIdx = s.topIdx := topIdx_envLe (envLe_takeLabel s k)
    rw [positions_pushTempShaped]
    exact mem_positions_pushTemp _ _ ((mem_positions_removeTop _ q).mpr ⟨by rw [takeLabel_positions]; exact hq, by rw [ht]; exact hf⟩)

theorem valAt_dropBlockFrame (r : Sem) (keep : Option Nat) {s : SState} {q : Pos} (hq : q ∈ s.positions)
    (hf : q.frameOf < s.topIdx) :
    (dropBlockFrame r keep s).valAt q = s.valAt q ∨ ∃ c, (dropBlockFrame r keep s).valAt q = fun _ => c := by
  rw [dropBlockFrame_eq]
  cases keep with
  | none => exact .inl (valAt_removeTop s hf)
  | some k =>
    have ht : (s.takeLabel k).topIdx = s.topIdx := topIdx_envLe (envLe_takeLabel s k)
    have hq' : q ∈ (s.takeLabel k).removeTop.positions :=
      (mem_positions_removeTop _ q).mpr ⟨by rw [takeLabel_positions]; exact hq, by rw [ht]; exact hf⟩
    rw [valAt_pushTempShaped, valAt_eq, lookup_pushTemp_old _ _ _ ((mem_positions _ q).mp hq'), ← valAt_eq,
      valAt_removeTop _ (by rw [ht]; exact hf)]
    rcases takeLabel_valAt s k q with e | e
    · exact .inl e
    · exact .inr ⟨_, e⟩

/-- A meaning below the top frame stays ordered across the frame's removal (the live labels the same). -/
theorem ordered_dropBlockFrame {L : Nat → Prop} (r : Sem) (keep : Option Nat) {s : SState}
    (hlive : ∀ y, (dropBlockFrame r keep s).Live y ↔ s.Live y) {q : Pos} (hq : q ∈ s.positions)
    (hf : q.frameOf < s.topIdx) {b : Nat} (ho : Ordered L s b (s.valAt q)) :
    Ordered L (dropBlockFrame r keep s) b ((dropBlockFrame r keep s).valAt q) := by
  rcases valAt_dropBlockFrame r keep hq hf with e | ⟨c, e⟩
  · rw [e]
    exact ho.mono fun y hy => by
      rcases hy with ⟨hL, hn⟩ | ⟨hl, hxy⟩
      · exact .inl ⟨hL, fun h' => hn ((hlive y).mp h')⟩
      · exact .inr ⟨(hlive y).mpr hl, hxy⟩
  · rw [e]; exact FT.const _ _

/-- The frame removed from a state of one frame (the block's frame pushed on an empty state): nothing is left. -/
theorem dropBlockFrame_rinv0 {L : Nat → Prop} {s : SState} (h : RInv L s) (r : Sem) (keep : Option Nat)
    (h0 : s.topIdx = 0) : RInv L (dropBlockFrame r keep s) ∧ (dropBlockFrame r keep s).env = [] := by
  have hlen : s.env.length ≤ 1 := by unfold topIdx at h0; omega
  have hsa1 : ShapeAt (match keep with | some k => s.takeLabel k | none => s) := by
    cases keep with
    | none => exact h.2.2
    | some k => exact takeLabel_shapeAt h.2.2 k
  have hlen1 : (match keep with | some k => s.takeLabel k | none => s).env.length ≤ 1 := by
    cases keep with
    | none => exact hlen
    | some k => rw [(envLe_takeLabel s k).1]; exact hlen
  have hrt : ∀ t : SState, t.env.length ≤ 1 → ShapeAt t → t.removeTop.env = [] ∧ ∀ p, t.removeTop.shape p = none := by
    intro t ht hsa
    refine ⟨List.eq_nil_of_length_eq_zero (by simp only [removeTop]; rw [List.length_dropLast]; omega), fun p => ?_⟩
    show (if p.frameOf = t.topIdx then none else t.shape p) = none
    split
    · rfl
    · rename_i hne
      cases e : t.shape p with
      | none => rfl
      | some x =>
        have := frameOf_lt_of_mem (hsa p x e).1
        unfold topIdx at hne; omega
  have hres : (dropBlockFrame r keep s).env = [] ∧ ∀ p, (dropBlockFrame r keep s).shape p = none := by
    obtain ⟨he, hsh⟩ := hrt _ hlen1 hsa1
    rw [dropBlockFrame_eq]
    cases keep with
    | none => exact ⟨he, hsh⟩
    | some k =>
      have he' : ((s.takeLabel k).removeTop.pushTemp (fun _ => r)).env = [] := by
        simp only [pushTemp]; simp only at he; rw [he]; simp
      unfold pushTempShaped
      dsimp only
      rw [he']
      exact ⟨he', hsh⟩
  have hnp : ∀ p, p ∉ (dropBlockFrame r keep s).positions := fun p hp => by
    rw [positions_eq, hres.1] at hp; simp at hp
  refine ⟨⟨fun q => ?_, fun r' x hr _ => absurd hr (hnp r'), fun p x hp => ?_⟩, hres.1⟩
  · rw [valAt_of_not_mem _ _ (hnp q)]; exact FT.const _ _
  · rw [hres.2 p] at hp; cases hp

end SState

namespace SState

theorem EnvBelow.mem {n : Nat} {s s' : SState} (h : EnvBelow n s s') {q : Pos} (hq : q ∈ s.positions)
    (hf : q.frameOf < n) : q ∈ s'.positions := by
  rw [mem_positions] at hq ⊢
  cases q with
  | bind f i =>
    simp only [lookup] at hq ⊢
    cases e : s.env[f]? with
    | none => rw [e] at hq; simp at hq
    | some fr =>
      rw [e] at hq
      obtain ⟨fr', h', hb, -⟩ := h f fr hf e
      rw [h']
      simp at hq ⊢
      omega
  | temp f i =>
    simp only [lookup] at hq ⊢
    cases e : s.env[f]? with
    | none => rw [e] at hq; simp at hq
    | some fr =>
      rw [e] at hq
      obtain ⟨fr', h', -, ht⟩ := h f fr hf e
      rw [h']
      simp at hq ⊢
      omega

theorem envBelow_dropLast (s : SState) : EnvBelow s.topIdx s s.dropLast ∧ s.dropLast.env.length = s.env.length := by
  refine ⟨fun f fr hf h => ⟨fr, ?_, rfl, Nat.le_refl _⟩, by simp [dropLast]⟩
  simp only [dropLast, List.getElem?_modify, h]
  simp [Nat.ne_of_gt hf]

end SState

namespace SState

theorem pushBlockFrame_fold (ds : List DeclInfo) (args : List Res) (s : SState) :
    pushBlockFrame ds args s = ((ds.zip args).map fun x => ({ ty := x.2.2, val := fun _ => x.2.1, decl := x.1 } : SBinding)).foldl
      pushBindShaped (s.pushFrame.pushBind unitSlot) := by
  unfold pushBlockFrame
  generalize s.pushFrame.pushBind unitSlot = t
  induction ds.zip args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d, r⟩ := x
    simp only [List.foldl_cons, List.map_cons]
    exact ih _

/-- **The block's frame pushed keeps the invariant**, given that each argument's label is live or unread: the frame is
new, the caller's frames and their meanings are as they were. -/
theorem pushBlockFrame_props {L : Nat → Prop} {s : SState} (hi : RInv L s) (ds : List DeclInfo) (args : List Res)
    (ha : ∀ a ∈ args, ∀ y, a.2.label = some y → (s.Live y ∨ ∀ q, Indep y (s.valAt q)) ∧ y < s.nextLoan) :
    RInv L (pushBlockFrame ds args s) ∧ OrdKeep L s (pushBlockFrame ds args s) ∧
      (pushBlockFrame ds args s).env.length = s.env.length + 1 ∧ EnvBelow s.env.length s (pushBlockFrame ds args s) ∧
      (∀ q ∈ s.positions, q ∈ (pushBlockFrame ds args s).positions) ∧ (pushBlockFrame ds args s).nextLoan = s.nextLoan := by
  have hi₁ := rinv_pushFrameB hi
  have hne₁ : s.pushFrame.env ≠ [] := by simp [pushFrame]
  have hi₀ : RInv L (s.pushFrame.pushBind unitSlot) := pushBind_rinv hi₁ unitSlot _ rfl
  have e₀ : EnvPush s.pushFrame (s.pushFrame.pushBind unitSlot) := envPush_pushBind _ _
  have hne₀ : (s.pushFrame.pushBind unitSlot).env ≠ [] := env_ne_of_envPush e₀ hne₁
  have ht₁ : s.pushFrame.topIdx = s.env.length := by simp [topIdx, pushFrame]
  have ht₀ : (s.pushFrame.pushBind unitSlot).topIdx = s.env.length := by rw [← ht₁]; unfold topIdx; rw [e₀.1]
  have hpb : s.pushFrame.pushBind unitSlot = pushBindShaped s.pushFrame unitSlot := rfl
  have o₀ : OrdKeep L s (s.pushFrame.pushBind unitSlot) :=
    (ordKeep_pushFrame s).trans' (fun q hq => (mem_positions_pushFrameB s q).mpr hq)
      (by rw [ht₁]; unfold topIdx; omega) (hpb ▸ ordKeep_pushBindShaped hi₁ unitSlot fun l h => by cases h)
  rw [pushBlockFrame_fold]
  obtain ⟨hi₂, o₂, l₂, e₂, p₂, n₂⟩ := foldl_pushBindShaped_props
    ((ds.zip args).map fun x => ({ ty := x.2.2, val := fun _ => x.2.1, decl := x.1 } : SBinding)) hi₀ hne₀
    (fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨_, rfl⟩)
    (fun b hb y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have hl := ha x.2 (List.of_mem_zip hx).2 y hy
      have hl₁ : (s.pushFrame.Live y ∨ ∀ q, Indep y (s.pushFrame.valAt q)) ∧ y < s.pushFrame.nextLoan := by
        refine ⟨hl.1.imp (live_pushFrameB s y).mpr fun hu q => ?_, hl.2⟩
        rw [valAt_pushFrameB]; exact hu q
      rw [hpb]
      exact lou1_pushBindShaped hi₁.2.2 hne₁ unitSlot _ rfl hl₁)
  refine ⟨hi₂, o₀.trans' (fun q hq => mem_positions_pushBind _ unitSlot ((mem_positions_pushFrameB s q).mpr hq))
      (by rw [ht₀]; unfold topIdx; omega) o₂, by rw [l₂, e₀.1]; simp [pushFrame], ?_,
    fun q hq => p₂ q (mem_positions_pushBind _ unitSlot ((mem_positions_pushFrameB s q).mpr hq)), by rw [n₂]; rfl⟩
  exact (envBelow_pushFrame _ s).trans ((ht₁ ▸ e₀.below).trans (ht₀ ▸ e₂))

end SState

end Ochr.Meaning
