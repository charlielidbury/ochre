import Ochr.Meaning.Strict.Match

/-!
# A block's call keeps the fundamental lemma (lead102)

`SM.blockCall` (D183, D187: a non-tail match on a number or on several constructors, `J`'s transported term, a sealed
block's call) runs its arguments, pushes the block's frame (the own-name slot, then each parameter holding its argument
at the argument's type), runs the body in tail position, pops the frame (the parameters' drops, the ends of the borrows
made in the frame, the frame's removal with the result's kept borrow parked below) and lends ([Lend]).
`fund_blockCall` composes the lemma at each: the arguments' (`ArgsGood`, from the caller), the push
(`sgood_pushBlockFrame`), the body's (the induction), the pop (`fund_popBlockFrame`), [Lend] (`sgood_setLent`).

THE ATTACK (why the frame cannot break the clause; lead102). The push binds each parameter to a result some run made
good, at that result's own type, its label recording that type (`LabOk`) and live or unread (`LoU`), which is exactly
what a `let` binds (`sgood_pushBindShaped`); the own-name slot holds `()` at `Unit`. The body is the induction. The pop
first drops the parameters as a `let` drops (`sgood_letDrop`, its ends checked, `DropTopOk`), then ends every borrow made
since the push or held in the frame (`EndsOk`, `sgood_foldOk`), so that, by holder counting (`SState.ends_hno`), the only
live label the frame still holds is the result's kept one; removing the frame then removes no other holder, so the live
labels, the typed futures and every position below the frame are as they were; the kept label's holder moves to a
temporary of the frame below holding the result, a member of the label's recorded type (the body's `LabOk`, `GoodRes`),
as `sgood_transfer` moves a holder. [Lend] changes only the lent sites. No state breaks it: a temporary of the frame
holding a borrow is ended with the frame; a result borrowing a by-move parameter has its label ended by the parameter's
drop, so nothing is kept (`blockKeep` reads liveness after the drops).
-/

namespace Ochr.Meaning.Strict
open Ochr.Meaning

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

variable (K φ) in
/-- What a block's arguments leave: a good state, and each argument good, its label recording its type and live or
unread there. -/
def ArgsGood (s : SState) (args : List Res) : Prop :=
  SGood K.dm K.Γ φ s ∧ ∀ a ∈ args, GoodRes K.dm.read a ∧ LabOk K.dm s a ∧ LoU s a.2.label

/-! ## `runT_heldKeep` at a block's argument (lead103)

A block's argument (`blockArg`: a place, a borrow, an in-place read) runs `readPlace` or `borrowPlace` then
`invalidate`: the first two write a record only at the fresh label `freshLoan` makes, the others none. -/

/-- A step keeps every existing label's record and does not lower the counter. -/
def HeldKeep (s s' : SState) : Prop :=
  s.nextLoan ≤ s'.nextLoan ∧ ∀ l, l < s.nextLoan → s'.heldTy l = s.heldTy l ∧ s'.heldMem l = s.heldMem l

theorem HeldKeep.refl (s : SState) : HeldKeep s s := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem HeldKeep.trans {a b c : SState} (h₁ : HeldKeep a b) (h₂ : HeldKeep b c) : HeldKeep a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun l hl =>
    ⟨(h₂.2 l (Nat.lt_of_lt_of_le hl h₁.1)).1.trans (h₁.2 l hl).1,
      (h₂.2 l (Nat.lt_of_lt_of_le hl h₁.1)).2.trans (h₁.2 l hl).2⟩⟩

theorem HeldKeep.of_eq {s s' : SState} (hn : s'.nextLoan = s.nextLoan) (ht : s'.heldTy = s.heldTy)
    (hm : s'.heldMem = s.heldMem) : HeldKeep s s' :=
  ⟨Nat.le_of_eq hn.symm, fun l _ => ⟨congrFun ht l, congrFun hm l⟩⟩

theorem nextLoan_invalidate (p : Place) (s : SState) : (invalidate K φ p s).nextLoan = s.nextLoan := by
  unfold invalidate
  generalize K.D.invalidated (scopeOf s) p = qs
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    unfold invalidateOne
    split
    · dsimp only
      split
      · rename_i h
        exact (setContent_shapeSub K φ _ _ _ _ h).2.trans (SState.shapeSub_access _ _ _).2
      · exact (SState.shapeSub_access _ _ _).2
    · rfl

theorem readPlace_heldKeep {p : Place} {copy : Bool} {s s' : SState} {r : Res}
    (h : readPlace K φ p copy s = some (r, s')) : HeldKeep s s' := by
  unfold readPlace at h
  obtain ⟨⟨⟨v, T, pos, steps⟩, s₁⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, e1, -, -⟩ := contentOf_view h1
  have k₁ : HeldKeep s s₁ := HeldKeep.of_eq (contentOf_shapeSub K φ p s h1).2
    (by rw [e1]; exact heldTy_access _ _ _) (by rw [e1]; exact heldMem_access _ _ _)
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact k₁
  · obtain ⟨⟨⟨⟩, s₂⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ht₂, hm₂⟩ := setContent_held h2
    have k₂ : HeldKeep s₁ s₂ := HeldKeep.of_eq (setContent_shapeSub K φ _ _ _ _ h2).2 ht₂ hm₂
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine k₁.trans (k₂.trans ?_)
    split
    · rename_i l _
      exact HeldKeep.of_eq ((SState.nextLoan_pushTempShaped _ _ _).trans (SState.shapeSub_takeLabel s₂ l).2)
        ((heldTy_pushTempShaped _ _ _).trans (heldTy_takeLabel _ _))
        ((heldMem_pushTempShaped _ _ _).trans (heldMem_takeLabel _ _))
    · exact .refl _

theorem borrowPlace_heldKeep {p : Place} {s s' : SState} {r : Res}
    (h : borrowPlace K φ p s = some (r, s')) : HeldKeep s s' := by
  unfold borrowPlace at h
  obtain ⟨⟨⟨v, T, pos, steps⟩, s₁⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, e1, -, -⟩ := contentOf_view h1
  have k₁ : HeldKeep s s₁ := HeldKeep.of_eq (contentOf_shapeSub K φ p s h1).2
    (by rw [e1]; exact heldTy_access _ _ _) (by rw [e1]; exact heldMem_access _ _ _)
  dsimp only at h
  split at h
  · cases h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine k₁.trans ⟨?_, fun l hl => ?_⟩
  · simp [SState.freshLoan, SState.setHeldMem, SState.setHeldTy, SState.nextLoan_pushTempShaped, nextLoan_setAt]
  · have hne : l ≠ s₁.nextLoan := Nat.ne_of_lt hl
    simp [SState.freshLoan, SState.setHeldMem, SState.setHeldTy, SState.setLent, hne, heldTy_pushTempShaped,
      heldMem_pushTempShaped, heldTy_setAt, heldMem_setAt]

theorem runT_place_heldKeep {tl : Bool} {hint : TyS} {p : Place} {s s' : SState} {r : Res}
    (h : runT K ρ φ tl hint (.place p) s = some (r, s')) : HeldKeep s s' := by
  rw [runT] at h
  rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
  · exact readPlace_heldKeep (SM.guarded_some h).2
  · exact .refl _

theorem runT_borrow_heldKeep {tl : Bool} {hint : TyS} {p : Place} {s s' : SState} {r : Res}
    (h : runT K ρ φ tl hint (.borrow p) s = some (r, s')) : HeldKeep s s' := by
  rw [runT] at h
  rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
  rotate_left
  · exact .refl _
  cases hb : SM.strictS K.dm.read (SM.guarded (ContentOk K φ p) (borrowPlace K φ p)) s with
  | none => rw [hb] at h; cases h
  | some y =>
    obtain ⟨r₀, s₁⟩ := y
    rw [hb] at h
    dsimp only at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb' := (SM.guarded_some (SM.strictS_some hb).1).2
    exact (borrowPlace_heldKeep hb').trans
      (HeldKeep.of_eq (nextLoan_invalidate p s₁) (invalidate_held p s₁).1 (invalidate_held p s₁).2)

/-- **`runT_heldKeep` at a block's argument**: what the matches' and `J`'s block calls need (`fund_blockArgs_aux`). -/
theorem runT_heldKeep_blockArg (qk : Place × Nat) {tl : Bool} {hint : TyS} {s s' : SState} {r : Res}
    (h : runT K ρ φ tl hint (blockArg qk) s = some (r, s')) : HeldKeep s s' := by
  unfold blockArg at h
  split at h
  · exact runT_place_heldKeep h
  · exact runT_borrow_heldKeep h
  · rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    · rcases headOf_some' h with ⟨p, -, h⟩ | h
      · exact readPlace_heldKeep (SM.guarded_some h).2
      · exact runT_place_heldKeep h
    · exact .refl _

/-- `pushBindShaped` keeps every label's record. -/
theorem held_pushBindShaped (s : SState) (b : SBinding) :
    (pushBindShaped s b).heldTy = s.heldTy ∧ (pushBindShaped s b).heldMem = s.heldMem := by
  unfold pushBindShaped
  split
  · simp only []
    split
    · simp [SState.pushBind, heldTy_takeLabel, heldMem_takeLabel]
    · simp [SState.pushBind, heldTy_takeLabel, heldMem_takeLabel]
  · simp [SState.pushBind]

/-- A `let`'s drop keeps every label's record and the counter. -/
theorem heldKeep_letDrop (s : SState) (held : Option Nat) :
    HeldKeep s ((match held with | some l => s.endLabel l | none => letLenders s).dropLast) := by
  have h1 : HeldKeep s (match held with | some l => s.endLabel l | none => letLenders s) := by
    cases held with
    | some l => exact HeldKeep.of_eq (SState.shapeSub_endLabel _ _).2 (heldTy_endLabel _ _) (heldMem_endLabel _ _)
    | none =>
      show HeldKeep s (letLenders s)
      unfold letLenders
      split
      · exact HeldKeep.of_eq (SState.shapeSub_access _ _ _).2 (heldTy_access _ _ _) (heldMem_access _ _ _)
      · exact .refl _
  exact h1.trans (HeldKeep.of_eq (SState.shapeSub_dropLast _).2 rfl rfl)

theorem heldKeep_pushBindShaped (s : SState) (b : SBinding) : HeldKeep s (pushBindShaped s b) :=
  HeldKeep.of_eq (SState.nextLoan_pushBindShaped' s b) (held_pushBindShaped s b).1 (held_pushBindShaped s b).2

/-! The records a join's drop keeps (moved here from `Clauses2.lean` for `runT_heldKeepG`'s matches). -/

/-- Two states with the same label records. -/
def HeldSame (s s' : SState) : Prop := s'.heldTy = s.heldTy ∧ s'.heldMem = s.heldMem

theorem heldSame_access (s : SState) (p : Pos) (hit : List Step → Bool) : HeldSame s (s.access p hit) :=
  ⟨heldTy_access s p hit, heldMem_access s p hit⟩

theorem heldSame_endLabel (s : SState) (l : Nat) : HeldSame s (s.endLabel l) :=
  ⟨heldTy_endLabel s l, heldMem_endLabel s l⟩

theorem heldSame_setAt (s : SState) (p : Pos) (g : SVal) : HeldSame s (s.setAt p g) :=
  ⟨heldTy_setAt s p g, heldMem_setAt s p g⟩

theorem HeldSame.trans {a b c : SState} (h₁ : HeldSame a b) (h₂ : HeldSame b c) : HeldSame a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem heldSame_refl (s : SState) : HeldSame s s := ⟨rfl, rfl⟩

theorem heldSame_accessLentPrefix (pos : Pos) (steps : List Step) (s : SState) :
    HeldSame s (accessLentPrefix pos steps s) := by
  rcases accessLentPrefix_cases pos steps s with e | ⟨p', hit, e⟩
  · rw [e]; exact heldSame_refl _
  · rw [e]; exact heldSame_access _ _ _

theorem heldSame_dropAt (q : Place) (pos : Pos) (steps : List Step) (s : SState) :
    HeldSame s (dropAt K φ q pos steps s) := by
  unfold dropAt
  split
  · exact heldSame_endLabel _ _
  · dsimp only
    split
    · exact heldSame_refl _
    · split
      · exact (heldSame_access _ _ _).trans (heldSame_setAt _ _ _)
      · exact heldSame_refl _

theorem heldSame_joinDrop (entry : List Place) (t : Term) (s : SState) : HeldSame s (joinDrop K φ entry t s) := by
  unfold joinDrop
  generalize K.D.joinMoves (scopeOf s) entry t = qs
  induction qs generalizing s with
  | nil => exact heldSame_refl _
  | cons q qs ih =>
    rw [List.foldl_cons]
    refine HeldSame.trans ?_ (ih _)
    split
    · exact (heldSame_accessLentPrefix _ _ _).trans (heldSame_dropAt q _ _ _)
    · exact heldSame_refl _

/-! ## The block's call keeps the records (lead104)
Each piece writes `heldTy`/`heldMem` nowhere (the frame's push, the drops, the ends, the frame's removal and park, [Lend])
and keeps the counter; with the arguments' and the body's runs keeping them, so does `SM.blockCall`. -/

theorem heldKeep_access (s : SState) (p : Pos) (hit : List Step → Bool) : HeldKeep s (s.access p hit) :=
  HeldKeep.of_eq (SState.shapeSub_access _ _ _).2 (heldTy_access _ _ _) (heldMem_access _ _ _)

theorem heldKeep_endLabel (s : SState) (l : Nat) : HeldKeep s (s.endLabel l) :=
  HeldKeep.of_eq (SState.shapeSub_endLabel _ _).2 (heldTy_endLabel _ _) (heldMem_endLabel _ _)

theorem heldKeep_invalidate (p : Place) (s : SState) : HeldKeep s (invalidate K φ p s) :=
  HeldKeep.of_eq (nextLoan_invalidate p s) (invalidate_held p s).1 (invalidate_held p s).2

theorem heldKeep_accessLentPrefix (pos : Pos) (steps : List Step) (s : SState) :
    HeldKeep s (accessLentPrefix pos steps s) := by
  rcases accessLentPrefix_cases pos steps s with e | ⟨p', hit, e⟩
  · rw [e]; exact .refl _
  · rw [e]; exact heldKeep_access _ _ _

theorem heldKeep_joinDrop (entry : List Place) (t : Term) (s : SState) : HeldKeep s (joinDrop K φ entry t s) :=
  HeldKeep.of_eq (shapeSub_joinDrop K φ entry t s).2 (heldSame_joinDrop entry t s).1 (heldSame_joinDrop entry t s).2

theorem heldKeep_entryCap (s : SState) (qk : Place × Nat) : HeldKeep s (entryCap K φ s qk) := by
  unfold entryCap
  dsimp only
  split
  all_goals (try split)
  all_goals first
    | exact (heldKeep_access _ _ _).trans (heldKeep_invalidate _ _)
    | exact heldKeep_invalidate _ _
    | exact heldKeep_access _ _ _
    | exact .refl _

theorem heldKeep_entryAccess (bc : List Place × List (Place × Nat)) (s : SState) :
    HeldKeep s (entryAccess K φ bc s) := by
  unfold entryAccess
  have h1 : ∀ (qs : List Place) (t : SState), HeldKeep t (qs.foldl entryReroot t) := by
    intro qs
    induction qs with
    | nil => intro t; exact .refl _
    | cons q qs ih =>
      intro t
      refine HeldKeep.trans ?_ (ih _)
      unfold entryReroot
      split
      · exact heldKeep_accessLentPrefix _ _ _
      · exact .refl _
  have h2 : ∀ (qs : List (Place × Nat)) (t : SState), HeldKeep t (qs.foldl (entryCap K φ) t) := by
    intro qs
    induction qs with
    | nil => intro t; exact .refl _
    | cons qk qs ih => intro t; exact (heldKeep_entryCap t qk).trans (ih _)
  exact (h1 _ _).trans (h2 _ _)

theorem heldKeep_dropTop (s : SState) : HeldKeep s (dropTop s) := by
  unfold dropTop
  cases topHeld s with
  | some l => exact heldKeep_letDrop s (some l)
  | none => exact heldKeep_letDrop s none

theorem heldKeep_dropBinds : ∀ (n : Nat) {s s' : SState}, dropBinds K φ n s = some s' → HeldKeep s s'
  | 0, s, s', h => by
    simp only [dropBinds, Option.some.injEq] at h
    subst h; exact .refl _
  | n + 1, s, s', h => by
    simp only [dropBinds] at h
    split at h
    · exact (heldKeep_dropTop s).trans (heldKeep_dropBinds n h)
    · cases h

theorem heldKeep_foldl_endLabel : ∀ (ls : List Nat) (s : SState), HeldKeep s (ls.foldl SState.endLabel s)
  | [], s => .refl _
  | l :: ls, s => (heldKeep_endLabel s l).trans (heldKeep_foldl_endLabel ls _)

theorem heldKeep_dropBlockFrame (r : Sem) (keep : Option Nat) (s : SState) :
    HeldKeep s (dropBlockFrame r keep s) := by
  refine HeldKeep.of_eq (SState.nextLoan_dropBlockFrame r keep s) ?_ ?_ <;> rw [SState.dropBlockFrame_eq] <;>
    cases keep
  · rfl
  · rw [heldTy_pushTempShaped]; exact heldTy_takeLabel _ _
  · rfl
  · rw [heldMem_pushTempShaped]; exact heldMem_takeLabel _ _

theorem heldKeep_popBlockFrame {isRef : Bool} {start n : Nat} {r : Sem} {lab : Option Nat} {s s' : SState}
    {keep : Option Nat} (h : popBlockFrame K φ isRef start n r lab s = some (s', keep)) : HeldKeep s s' := by
  unfold popBlockFrame at h
  obtain ⟨s₆, h6, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact (heldKeep_dropBinds n h6).trans ((heldKeep_foldl_endLabel _ _).trans (heldKeep_dropBlockFrame _ _ _))

theorem heldKeep_foldl_pushBindShaped : ∀ (bs : List SBinding) (t : SState), HeldKeep t (bs.foldl pushBindShaped t)
  | [], t => .refl _
  | b :: bs, t => (heldKeep_pushBindShaped t b).trans (heldKeep_foldl_pushBindShaped bs _)

theorem heldKeep_pushBlockFrame (ds : List DeclInfo) (args : List Res) (s : SState) :
    HeldKeep s (pushBlockFrame ds args s) := by
  rw [SState.pushBlockFrame_fold]
  refine HeldKeep.trans ?_ (heldKeep_foldl_pushBindShaped _ _)
  exact HeldKeep.of_eq rfl rfl rfl

theorem heldKeep_lendSites (sites : List Site) (lab : Option Nat) (s : SState) : HeldKeep s (lendSites sites lab s) := by
  rcases lendSites_eq sites lab s with e | ⟨k, xs, e⟩ <;> rw [e]
  · exact .refl _
  · exact HeldKeep.of_eq rfl rfl rfl

theorem heldKeep_blockArgs {run1 : Place × Nat → SM Res}
    (h1 : ∀ qk s r s', run1 qk s = some (r, s') → HeldKeep s s') :
    ∀ (caps : List (Place × Nat)) (s s₁ : SState) (args : List Res),
      SM.blockArgs run1 caps s = some (args, s₁) → HeldKeep s s₁
  | [], s, s₁, args, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact .refl _
  | qk :: qs, s, s₁, args, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨x, s₂, h2, h⟩ := SM.bind_some h
    obtain ⟨rs, s₃, h3, h⟩ := SM.bind_some h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact (h1 qk _ _ _ h2).trans (heldKeep_blockArgs h1 qs _ _ _ h3)

/-- **A block's call keeps every existing label's record and the counter**, given its arguments' and its body's runs do:
the frame's push binds, the pop drops, ends and removes (its park takes and re-places the kept label's holder), [Lend]
writes `lent` only. -/
theorem heldKeep_blockCall {isRef : Bool} {ds : List DeclInfo} {argsRun : SM (List Res)} {bodyRun : SM Res}
    (hA : ∀ s args s₁, argsRun s = some (args, s₁) → HeldKeep s s₁)
    (hB : ∀ s r s₁, bodyRun s = some (r, s₁) → HeldKeep s s₁)
    {s s' : SState} {r : Res} (h : SM.blockCall K φ isRef ds argsRun bodyRun s = some (r, s')) : HeldKeep s s' := by
  unfold SM.blockCall at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨args, s₃⟩, h3, ⟨⟨rv, R⟩, s₅⟩, h5, ⟨s₈, keep⟩, h8, h⟩ := h
  simp only [Pure.pure, Option.some.injEq] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  exact (hA _ _ _ h3).trans ((heldKeep_pushBlockFrame _ _ _).trans ((hB _ _ _ h5).trans
    ((heldKeep_popBlockFrame h8).trans (heldKeep_lendSites _ _ _))))

/-! ## The closure's formation, the call and the assignment keep the records (lead104) -/

/-- A capture's access and move write no record. -/
theorem heldKeep_capStep (s : SState) (i : Nat) : HeldKeep s (capStep K s i) := by
  unfold capStep
  split
  · dsimp only
    split
    · exact heldKeep_access _ _ _
    · exact (heldKeep_access _ _ _).trans
        (HeldKeep.of_eq (nextLoan_setAt _ _ _) (heldTy_setAt _ _ _) (heldMem_setAt _ _ _))
  · exact .refl _

theorem heldKeep_foldl_capStep : ∀ (is : List Nat) (s : SState), HeldKeep s (is.foldl (capStep K) s)
  | [], s => .refl _
  | i :: is, s => (heldKeep_capStep s i).trans (heldKeep_foldl_capStep is _)

theorem heldKeep_foldl_takeLabel : ∀ (ls : List Nat) (s : SState), HeldKeep s (ls.foldl SState.takeLabel s)
  | [], s => .refl _
  | l :: ls, s => (HeldKeep.of_eq (SState.shapeSub_takeLabel s l).2 (heldTy_takeLabel _ _) (heldMem_takeLabel _ _)).trans
      (heldKeep_foldl_takeLabel ls _)

/-- A write of a label's record at the label `freshLoan` gives (the counter's value) keeps every record below it. -/
theorem heldKeep_freshWrite (s₁ : SState) (g : Pos → SVal → SVal) (w : SVal) (xs : List Site) (T : TyM) (v : Sem) :
    HeldKeep s₁ (((((s₁.freshLoan.2.mapVals g).pushTempShaped w s₁.freshLoan.1).setLent s₁.freshLoan.1 xs).setHeldTy
      s₁.freshLoan.1 T).setHeldMem s₁.freshLoan.1 v) := by
  refine ⟨?_, fun l hl => ?_⟩
  · simp [SState.freshLoan, SState.setHeldMem, SState.setHeldTy, SState.setLent, SState.mapVals,
      SState.nextLoan_pushTempShaped]
  · have hne := Nat.ne_of_lt hl
    simp [SState.freshLoan, SState.setHeldMem, SState.setHeldTy, SState.setLent, SState.mapVals, hne,
      heldTy_pushTempShaped, heldMem_pushTempShaped]

/-- A call's application (`callOfL`) writes a record only at the label `freshLoan` gives, the counter's value after the
borrow arguments' holders are taken: below the counter nothing is written. -/
theorem heldKeep_callOfL.{u} (Lv : Lvl.{u}) {C : Type u} (t : Tel Lv.Code PUnit C) (fv : Sem) (args : List Res)
    {s s' : SState} {r : Res} (h : callOfL Lv t fv args s = some (r, s')) : HeldKeep s s' := by
  unfold callOfL at h
  dsimp only at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact (heldKeep_foldl_takeLabel _ s).trans (HeldKeep.of_eq rfl rfl rfl)
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact (heldKeep_foldl_takeLabel _ s).trans (heldKeep_freshWrite _ _ _ _ _ _)
  · cases h

/-- The assignment's write: an access, the old borrow's end at a root, the content, the new holder; no record. -/
theorem heldKeep_assignAt {p : Place} {v : Sem} {lab : Option Nat} {s s' : SState} {r : Res}
    (h : assignAt K φ p v lab s = some (r, s')) : HeldKeep s s' := by
  unfold assignAt at h
  cases hr : resolve s p with
  | none => rw [hr] at h; cases h
  | some ps =>
  obtain ⟨pos, steps⟩ := ps
  rw [hr] at h
  dsimp only at h
  have k₂ : ∀ s₂ : SState, s₂ = s ∨ s₂ = s.access pos (dataHit steps) → HeldKeep s s₂ := by
    rintro s₂ (rfl | rfl)
    · exact .refl _
    · exact heldKeep_access _ _ _
  generalize hs₂ : (if (steps.isEmpty && (s.shape pos).isSome) = true then s
    else s.access pos (dataHit steps)) = s₂ at h
  have k₂ := k₂ s₂ (by rw [← hs₂]; split <;> simp)
  split at h
  · cases h
  rename_i s₄ h3
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have k₄ : HeldKeep _ s₄ :=
    HeldKeep.of_eq (setContent_shapeSub K φ _ _ _ _ h3).2 (setContent_held h3).1 (setContent_held h3).2
  refine (k₂.trans (HeldKeep.trans ?_ k₄)).trans ?_
  · split
    · split
      · exact heldKeep_endLabel _ _
      · exact .refl _
    · exact .refl _
  · split
    · exact HeldKeep.of_eq (SState.shapeSub_takeLabel _ _).2 (heldTy_takeLabel _ _) (heldMem_takeLabel _ _)
    · exact .refl _

mutual
/-- **A run keeps every existing label's record and does not lower the counter** (lead103): the whole-run induction on
`runT`'s measure, skeleton and decreasing proof as `runT_rinvG`. Each open clause is tagged `BLOCK(D187) heldKeep`
with the operation it needs a lemma about ("writes `heldTy`/`heldMem` only at a fresh label, or not at all"). -/
theorem runT_heldKeepG : ∀ (tl : Bool) (t : Term) (hint : TyS) (s s' : SState) (r : Res),
    runT K ρ φ tl hint t s = some (r, s') → HeldKeep s s'
  | tl, .place p, hint, s, s', r, h => runT_place_heldKeep h
  | tl, .borrow p, hint, s, s', r, h => runT_borrow_heldKeep h
  | tl, .val v, hint, s, s', r, h => by
    obtain ⟨T, e, -⟩ := run_val_eq K ρ φ hint v s (curVal_of_runT_val (by rw [h]; rfl))
    rw [e] at h
    obtain ⟨-, rfl⟩ := strictVal_some h
    exact .refl _
  | tl, .const n, hint, s, s', r, h => by
    rw [runT] at h; split at h
    · cases h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .sort l, hint, s, s', r, h => by
    rw [runT] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .nat, hint, s, s', r, h => by
    rw [runT] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .unit, hint, s, s', r, h => by
    rw [runT] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .zero, hint, s, s', r, h => by
    rw [runT] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .tt, hint, s, s', r, h => by
    rw [runT] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h); exact .refl _
  | tl, .cong f g, hint, s, s', r, h => by
    rw [runT] at h
    obtain ⟨rfl, -⟩ := premises_some K ρ φ [g] h
    exact .refl _
  | tl, .seq u w, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨u', s₂, h2a, h2⟩ := SM.bind_some h2
    have es : s₂ = discardEnd x.2 s₁ := (SM.guardMod_some h2a).2
    subst es
    have kd : HeldKeep s₁ (discardEnd x.2 s₁) := by
      unfold discardEnd
      split
      · exact HeldKeep.of_eq (SState.shapeSub_endLabel _ _).2 (heldTy_endLabel _ _) (heldMem_endLabel _ _)
      · exact .refl _
    exact (runT_heldKeepG false u _ s s₁ x h1).trans (kd.trans (runT_heldKeepG tl w _ _ s' r h2))
  | tl, .succ u, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    obtain ⟨⟨v, R⟩, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    dsimp only at h2
    cases hl : R.label with
    | some _ => rw [hl] at h2; cases h2
    | none =>
      rw [hl] at h2
      obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h2)
      exact runT_heldKeepG false u _ s _ (v, R) h1
  | tl, .ref A, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h2)
    exact runT_heldKeepG false A _ s _ x h1
  | tl, .eq A a b, hint, s, s', r, h => by
    rw [runT] at h
    have e := SM.onCopy_state h
    subst e
    exact .refl _
  | tl, .id A t u, hint, s, s', r, h => by
    rw [runT] at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .refl _
  | tl, .ascribe u A, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    have e := SM.onCopy_state h1
    subst e
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
    exact runT_heldKeepG false u _ _ _ y h3
  | tl, .letIn x u w, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨v, T⟩, s₁⟩, h1, ⟨⟨r', R⟩, s₃⟩, h2, h3⟩ := h
    obtain ⟨-, h3⟩ := open Classical in ite_none_some h3
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
    exact (runT_heldKeepG false u _ s s₁ (v, T) h1).trans ((heldKeep_pushBindShaped _ _).trans
      ((runT_heldKeepG tl w _ _ s₃ (r', R) h2).trans (heldKeep_letDrop _ _)))
  | tl, .matchNat p z u, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tg, s₁⟩, h1, h⟩ := h
    obtain ⟨pos, steps, -, rfl⟩ := tagOf_some K φ (SM.guarded_some h1).2
    refine (heldKeep_access s pos (tagHit steps)).trans ?_
    split at h
    · -- the block's call (D183, D187): [Entry], the arguments, the frame, the body by the induction, the pop, [Lend]
      split at h
      · simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨_u, _hu, h⟩ := h
        have _hw := wt_blockBodyOf_le K φ (s.access pos (tagHit steps)) (.matchNat p z u)
        exact (heldKeep_entryAccess _ _).trans (heldKeep_blockCall
          (fun s₀ args s₁ h3 => heldKeep_blockArgs (fun qk _ _ _ h => runT_heldKeep_blockArg qk h) _ s₀ s₁ args h3)
          (fun s₄ r₄ s₅ h5 => runT_heldKeepG true _ hint s₄ s₅ r₄ h5) h)
      · cases h
    -- in tail position: the arm, then the join's drop
    split at h
    · simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨rr, s₂⟩, h2, _, -, h⟩ := h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (runT_heldKeepG tl z _ _ s₂ _ h2).trans (heldKeep_joinDrop _ _ _)
    · simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨rr, s₂⟩, h2, _, -, h⟩ := h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (runT_heldKeepG tl u _ _ s₂ _ h2).trans (heldKeep_joinDrop _ _ _)
    · cases h
  | tl, .matchInd p n arms, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tg, s₁⟩, h1, h⟩ := h
    obtain ⟨pos, steps, -, rfl⟩ := tagOf_some K φ (SM.guarded_some h1).2
    refine (heldKeep_access s pos (tagHit steps)).trans ?_
    split at h
    · -- the block's call (D183, D187), as on a number
      rename_i htl; obtain ⟨htl, -, -⟩ := htl
      split at h
      · simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨_u, _hu, h⟩ := h
        have _hw := wt_blockBodyOf_le K φ (s.access pos (tagHit steps)) (.matchInd p n arms)
        exact (heldKeep_entryAccess _ _).trans (heldKeep_blockCall
          (fun s₀ args s₁ h3 => heldKeep_blockArgs (fun qk _ _ _ h => runT_heldKeep_blockArg qk h) _ s₀ s₁ args h3)
          (fun s₄ r₄ s₅ h5 => runT_heldKeepG true _ hint s₄ s₅ r₄ h5) h)
      · cases h
    split at h
    · -- the arm (`runArm`), then the join's drop unless on a proof or a one-constructor type
      rename_i c _
      try dsimp only at h
      cases h2 : runArm K ρ φ tl (tailHint tl hint) c arms (s.access pos (tagHit steps)) with
      | none => rw [h2] at h; cases h
      | some a =>
        rw [h2] at h
        obtain ⟨⟨r', R⟩, s₂⟩ := a
        simp only [Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, h⟩ := h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine (runArm_heldKeepG tl arms (tailHint tl hint) c _ s₂ (r', R) h2).trans ?_
        cases tg <;> first | exact .refl _ | (dsimp only; split; exact .refl _; exact heldKeep_joinDrop _ _ _)
    · -- an erased match on a proof with other than one arm, or of a non-subsingleton (D229): the state as it was
      split at h
      · split at h
        · obtain ⟨c, R, s₂, -, -, hr, hs'⟩ := SM.anyArm_some h
          subst hr hs'
          exact .refl _
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact .refl _
      · cases h
  | tl, .call f args hd, hint, s, s', r, h => by
    rw [runT] at h
    dsimp only at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    rcases hbh : blockHead? f with _ | ⟨⟨body, c, ds⟩, hw⟩ <;> rw [hbh] at h <;> dsimp only at h
    rotate_left
    · -- a sealed block's call (D183, D187): its arguments (`runArgs_heldKeepG`), its body at its codomain (the IH)
      exact heldKeep_blockCall (fun s₀ as s₁ h1 => runArgs_heldKeepG _ _ args [] s₀ s₁ as h1)
        (fun s₄ r₄ s₅ h5 => by
          have _hw' := hw.1
          exact runT_heldKeepG true body _ s₄ s₅ r₄ h5) h
    -- the head read in place or run, the arguments, the application (`callOfL`; a proof head: the state as it was)
    obtain ⟨fv, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨as, s₂, h3, h4⟩ := SM.bind_some h2
    have k₁ : HeldKeep s s₁ := by
      rcases SM.headOf_some h1 with ⟨p, h1⟩ | h1
      · exact readPlace_heldKeep (SM.guarded_some h1).2
      · rcases RunCtx.headRun_some h1 with h1 | ⟨e, -⟩
        · exact runT_heldKeepG false f _ s s₁ fv h1
        · rw [e]; exact .refl _
    have k₂ := runArgs_heldKeepG _ _ args [] s₁ s₂ as h3
    obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
    unfold callOf at h4
    refine k₁.trans (k₂.trans ?_)
    split at h4 <;> first
      | exact heldKeep_callOfL _ _ _ _ h4
      | (cases h4; exact .refl _)
      | cases h4
  | tl, .pi hs ds c, hint, s, s', r, h => by
    rw [runT] at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .refl _
  | tl, .tind n args, hint, s, s', r, h => by
    rw [runT] at h
    cases hd : K.Γ.find? (·.name == n) with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      obtain ⟨ps, s₁, h1, h2⟩ := SM.bind_some h
      have e := runParams_state K ρ φ d args 0 [] s s₁ ps h1
      subst e
      obtain ⟨-, h2⟩ := open Classical in ite_none_some h2
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
      exact .refl _
  | tl, .ctor ty c hh ps args, hint, s, s', r, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    cases hd : K.Γ.find? (·.name == ty) with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      obtain ⟨psM, s₁, h1, h2⟩ := SM.bind_some h
      have e := runParams_state K ρ φ d ps 0 [] s s₁ psM h1
      subst e
      dsimp only at h2
      obtain ⟨⟨fs, sol⟩, s₂, h3, h4⟩ := SM.bind_some h2
      have k₂ := runFields_heldKeepG _ d c args 0 _ _ [] _ _ _ h3
      obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
      obtain ⟨rfl, -, -, -⟩ := ctorOut_inv (SM.strictS_some h4).1
      exact k₂
  | tl, .fix self hs ds c dec body, hint, s, s', r, h => by
    -- the closure's formation: the captures' accesses and moves (`capStep`); the body runs inside the closure's
    -- meaning, on its own states, never on this one
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    dsimp only at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (SM.strictS_some h).1)
    exact heldKeep_foldl_capStep _ _
  | tl, .prim n args, hint, s, s', r, h => by
    rcases run_prim_cases K ρ φ h with ⟨rfl, -⟩ | ⟨t, tl', ht, h'⟩ | ⟨p, h'⟩ | ⟨A, a, b, P, hJ, t, rfl, rfl⟩
    · exact .refl _
    · exact runAll_heldKeepG args t ht tl' hint s s' r h'
    · exact readPlace_heldKeep h'
    · -- `J`'s block's call (D184): its premises on copies, then the block's call as the match's
      rw [runT] at h
      rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
      rotate_left
      · exact .refl _
      obtain ⟨_, s₁, h1, hA⟩ := SM.bind_some h; rw [SM.onCopy_state h1] at hA
      obtain ⟨_, s₂, h2, hB⟩ := SM.bind_some hA; rw [SM.onCopy_state h2] at hB
      obtain ⟨_, s₃, h3, hC⟩ := SM.bind_some hB; rw [SM.onCopy_state h3] at hC
      obtain ⟨_, s₄, h4, hD⟩ := SM.bind_some hC; rw [SM.onCopy_state h4] at hD
      obtain ⟨_, s₅, h5, hE⟩ := SM.bind_some hD; rw [SM.onCopy_state h5] at hE
      obtain ⟨rPa, s₆, h6, hF⟩ := SM.bind_some hE; rw [SM.onCopy_state h6] at hF
      revert hF; generalize rPa = rPa; intro h
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_u, _hu, h⟩ := h
      have _hw := wt_blockBodyOf_le K φ s t
      exact (heldKeep_entryAccess _ _).trans (heldKeep_blockCall
        (fun s₀ args s₁ h3 => heldKeep_blockArgs (fun qk _ _ _ h => runT_heldKeep_blockArg qk h) _ s₀ s₁ args h3)
        (fun s₄ r₄ s₅ h5 => runT_heldKeepG true _ _ s₄ s₅ r₄ h5) h)
  | tl, .assign p u, hint, s, s', r, h => by
    -- the right-hand side (the IH), the write (`heldKeep_assignAt`), the invalidation
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, -⟩
    rotate_left
    · exact .refl _
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨v, R⟩, s₁⟩, h2, h⟩ := h
    dsimp only at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    have k₁ := runT_heldKeepG false u _ s s₁ (v, R) h2
    cases ha : SM.guarded (AssignOk K φ p) (assignAt K φ p v R.label) s₁ with
    | none => rw [ha] at h; cases h
    | some y =>
      obtain ⟨r₀, s₃⟩ := y
      rw [ha] at h
      dsimp only at h
      obtain ⟨-, h⟩ := open Classical in ite_none_some h
      obtain ⟨-, h⟩ := open Classical in ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact k₁.trans ((heldKeep_assignAt (SM.guarded_some ha).2).trans (heldKeep_invalidate _ _))
termination_by tl t _ _ _ _ _ => 2 * wt t + (if tl then 0 else 1)
decreasing_by all_goals first
  | (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))
  | (subst_vars; simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte] at *; omega)

theorem runAll_heldKeepG : ∀ (ts : List Term) (t : Term), t ∈ ts →
    ∀ (tl' : Bool) (hint : TyS) (s s' : SState) (r : Res), runT K ρ φ tl' hint t s = some (r, s') → HeldKeep s s'
  | [], t, ht, _, _, _, _, _, _ => absurd ht List.not_mem_nil
  | a :: as, t, ht, tl', hint, s, s', r, h => by
    rw [List.mem_cons] at ht
    rcases ht with e | ht'
    · rw [e] at h; exact runT_heldKeepG tl' a hint s s' r h
    · exact runAll_heldKeepG as t ht' tl' hint s s' r h
termination_by ts _ _ _ _ _ _ _ _ => 2 * wtL ts + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))

theorem runArgs_heldKeepG (stmt : Bool) (fT : TyM) : ∀ (args : List Term) (earlier : List Sem) (s s' : SState)
    (rs : List Res), runArgs K ρ φ stmt fT earlier args s = some (rs, s') → HeldKeep s s'
  | [], earlier, s, s', rs, h => by
    simp only [runArgs] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact .refl _
  | a :: as, earlier, s, s', rs, h => by
    simp only [runArgs] at h
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    have k₁ : HeldKeep s s₁ := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, -, -⟩
      · exact runT_heldKeepG false a _ s s₁ x h1
      · exact .refl _
    exact k₁.trans (runArgs_heldKeepG stmt fT as _ s₁ _ y h3)
termination_by args _ _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))

theorem runFields_heldKeepG (stmt : Bool) (d : IndDecl) (c : Nat) : ∀ (args : List Term) (i : Nat) (rh : Option Rec)
    (sol : List (Option Sem)) (earlier : List Sem) (s s' : SState) (fs : List Sem × List (Option Sem)),
    runFields K ρ φ stmt d c i rh sol earlier args s = some (fs, s') → HeldKeep s s'
  | [], i, rh, sol, earlier, s, s', fs, h => by
    simp only [runFields] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact .refl _
  | a :: as, i, rh, sol, earlier, s, s', fs, h => by
    rw [runFields.eq_def] at h; simp only at h
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨h2, -⟩ := SM.ite_fail_some h2
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    have k₁ : HeldKeep s s₁ := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, -, -⟩
      · exact runT_heldKeepG false a _ s s₁ x h1
      · exact .refl _
    exact k₁.trans (runFields_heldKeepG stmt d c as _ _ _ _ s₁ _ y h3)
termination_by args _ _ _ _ _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))

theorem runArm_heldKeepG : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat) (s s' : SState) (r : Res),
    runArm K ρ φ tl hint c arms s = some (r, s') → HeldKeep s s'
  | _, [], hint, c, s, s', r, h => by
    simp only [runArm, SM.fail] at h; cases h
  | tl, (_, t) :: rest, hint, c, s, s', r, h => by
    simp only [runArm] at h
    split at h
    · exact runT_heldKeepG tl t hint s s' r h
    · exact runArm_heldKeepG tl rest hint (c - 1) s s' r h
termination_by tl arms _ _ _ _ _ _ => 2 * wtA arms + (if tl then 0 else 1) + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))
end

/-- **A run keeps every existing label's recorded type and record** (BLOCK(D187)): `runT_heldKeepG`'s second part. It
carries an earlier argument's `LabOk` across a later argument's run (`fund_runArgs_aux`; the block's arguments use
`runT_heldKeep_blockArg`, proved without the induction). -/
theorem runT_heldKeep {tl : Bool} {hint : TyS} {t : Term} {s s' : SState} {r : Res}
    (h : runT K ρ φ tl hint t s = some (r, s')) :
    ∀ l, l < s.nextLoan → s'.heldTy l = s.heldTy l ∧ s'.heldMem l = s.heldMem l :=
  (runT_heldKeepG tl t hint s s' r h).2

/-- A new empty frame keeps the invariant: no position, value, type, holder or label changes. -/
theorem sgood_pushFrame {s : SState} (hs : SGood K.dm K.Γ φ s) : SGood K.dm K.Γ φ s.pushFrame := by
  have hlive : ∀ y, y ∈ s.pushFrame.liveLabels ↔ y ∈ s.liveLabels := fun y => SState.live_pushFrameB s y
  have hTF : ∀ ψ, TypedF K.dm K.Γ φ s.pushFrame ψ ↔ TypedF K.dm K.Γ φ s ψ := typedF_congr hlive rfl
  have hty : s.pushFrame.tyAt = s.tyAt := by
    funext p
    have e : s.pushFrame.env = s.env ++ [({} : SFrame)] := rfl
    cases p with
    | bind f i =>
      simp only [SState.tyAt, e]
      by_cases h : f < s.env.length
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]
        cases f - s.env.length <;> simp
    | temp f i => rfl
  refine ⟨fun ψ hψ f i hp => ?_, fun ψ hψ p l hl => ?_, fun l hl => hs.held l ((hlive l).mp hl),
    fun f i l hl => ?_, SState.rinv_pushFrameB hs.acyc, fun p l h => hs.fresh p l ?_, fun p q l => hs.uniq p q l⟩
  · rw [hTF] at hψ; rw [SState.valAt_pushFrameB, hty]
    exact hs.bind ψ hψ f i ((SState.mem_positions_pushFrameB s _).mp hp)
  · rw [hTF] at hψ; rw [SState.valAt_pushFrameB]; exact hs.holder ψ hψ p l hl
  · rw [hty]; exact hs.holderTy f i l hl
  · obtain ⟨ψ, v, hne⟩ := h
    exact ⟨ψ, v, by simpa [SState.toMean, SState.valAt_pushFrameB] using hne⟩

/-- Pushing bindings, each of a value good at its type whose label records that type and is live or unread, keeps the
invariant. -/
theorem foldl_sgood_push : ∀ (bl : List SBinding) {s : SState}, SGood K.dm K.Γ φ s → s.env ≠ [] →
    (∀ b ∈ bl, ∃ v, b.val = (fun _ => v) ∧ GoodRes K.dm.read (v, b.ty) ∧ LabOk K.dm s (v, b.ty) ∧
      ∀ l, b.ty.label = some l → (s.Live l ∨ ∀ q, Indep l (s.valAt q)) ∧ l < s.nextLoan) →
    SGood K.dm K.Γ φ (bl.foldl pushBindShaped s)
  | [], _, hs, _, _ => hs
  | b :: bl, s, hs, hne, hb => by
    obtain ⟨v, hv, hg, hl, hlou⟩ := hb b (List.mem_cons_self ..)
    have hs' := sgood_pushBindShaped hs b hv hg hl hlou hne
    have hne' : (pushBindShaped s b).env ≠ [] := SState.env_ne_of_envPush (envPush_pushBindShaped s b) hne
    have hk := held_pushBindShaped s b
    refine foldl_sgood_push bl hs' hne' (fun b' hb' => ?_)
    obtain ⟨v', hv', hg', hl', hlou'⟩ := hb b' (List.mem_cons_of_mem _ hb')
    refine ⟨v', hv', hg', fun l h => ?_, fun l h => SState.lou1_pushBindShaped hs.acyc.2.2 hne b v hv (hlou' l h)⟩
    rw [hk.1, hk.2]; exact hl' l h

/-- **The push of a block's frame keeps the invariant** (BLOCK(D187), NEEDS A LEMMA): `pushBlockFrame` is `pushFrame`,
the own-name slot (`unitSlot`, `()` at `Unit`), then `pushBindShaped` of each parameter (`sgood_pushBindShaped` at each:
its argument's `GoodRes`, and its `LabOk`/`LoU` carried across the earlier pushes, which keep `heldTy`, `heldMem` and
every label's liveness, `live_pushBindShaped`). -/
theorem sgood_pushBlockFrame {s : SState} {args : List Res} (ha : ArgsGood K φ s args) (ds : List DeclInfo) :
    SGood K.dm K.Γ φ (pushBlockFrame ds args s) := by
  obtain ⟨hs, ha⟩ := ha
  rw [SState.pushBlockFrame_fold]
  have hs₁ := sgood_pushFrame hs
  have hne₁ : s.pushFrame.env ≠ [] := by simp [SState.pushFrame]
  have hs₀ : SGood K.dm K.Γ φ (pushBindShaped s.pushFrame unitSlot) :=
    sgood_pushBindShaped hs₁ unitSlot rfl (.inl ⟨(), rfl⟩) (fun l h => by cases h) (fun l h => by cases h) hne₁
  have hne₀ : (pushBindShaped s.pushFrame unitSlot).env ≠ [] :=
    SState.env_ne_of_envPush (envPush_pushBindShaped _ _) hne₁
  have hpb : s.pushFrame.pushBind unitSlot = pushBindShaped s.pushFrame unitSlot := rfl
  rw [hpb]
  have hk₀ := held_pushBindShaped s.pushFrame unitSlot
  refine foldl_sgood_push _ hs₀ hne₀ (fun b hb => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hg, hl, hlou⟩ := ha x.2 (List.of_mem_zip hx).2
  refine ⟨_, rfl, hg, fun l h => ?_, fun l h => ?_⟩
  · rw [hk₀.1, hk₀.2]; exact hl l h
  · have hl₁ := hlou l h
    have hl₂ : (s.pushFrame.Live l ∨ ∀ q, Indep l (s.pushFrame.valAt q)) ∧ l < s.pushFrame.nextLoan :=
      ⟨hl₁.1.imp (SState.live_pushFrameB s l).mpr fun hu q => by rw [SState.valAt_pushFrameB]; exact hu q, hl₁.2⟩
    exact SState.lou1_pushBindShaped hs₁.acyc.2.2 hne₁ unitSlot _ rfl hl₂

/-! ## The frame's removal keeps the invariant (lead103)

Why the removal cannot leave a position reading the removed frame: a position's meaning is a function of the future
alone (no pointers), so a position below the top frame can depend on the frame only through the futures of labels whose
holders sat in it. After the pop's ends, holder counting (`SState.ends_hno`: `liveLabels` lists a label once per holder,
and the ends end each listed one) leaves every live label but the kept one a holder below the top frame, and the kept
one is parked below. So the live labels are the same before and after (`dropBlockFrame_rinv`), their recorded types
too, the typed futures are the same set, and every position below reads what it read (`valAt_removeTop`), the kept
label's old holder `moved`. -/

theorem tyAt_removeTop (s : SState) {f i : Nat} (h : f < s.topIdx) :
    s.removeTop.tyAt (.bind f i) = s.tyAt (.bind f i) := by
  unfold SState.topIdx at h
  simp only [SState.removeTop, SState.tyAt, List.getElem?_dropLast, if_pos h]

theorem readsBelow_removeTop {s : SState} (hs : s.ReadsBelow) : s.removeTop.ReadsBelow := by
  intro q k ⟨ψ, x, hne⟩
  show k < s.nextLoan
  by_cases hq : q.frameOf < s.topIdx
  · exact hs q k ⟨ψ, x, by simpa [SState.toMean, SState.valAt_removeTop s hq] using hne⟩
  · have hn : q ∉ s.removeTop.positions := fun hm => hq ((SState.mem_positions_removeTop s q).mp hm).2
    simp [SState.toMean, SState.valAt_of_not_mem _ _ hn] at hne

theorem shape_removeTop_some {s : SState} (hsa : SState.ShapeAt s) {p : Pos} {x : Nat}
    (h : s.removeTop.shape p = some x) : s.shape p = some x ∧ p.frameOf < s.topIdx := by
  change (if p.frameOf = s.topIdx then none else s.shape p) = some x at h
  split at h
  · cases h
  · rename_i hne
    have := SState.frameOf_lt_of_mem (hsa p x h).1
    unfold SState.topIdx at hne ⊢
    exact ⟨h, by omega⟩

/-- A state with no frame is good (the block's frame pushed on an empty state, then removed). -/
theorem sgood_of_env_nil {s : SState} (hi : SState.RInv (fun _ => True) s) (he : s.env = []) :
    SGood K.dm K.Γ φ s := by
  have hnp : ∀ p, p ∉ s.positions := fun p hp => by rw [SState.positions_eq, he] at hp; simp at hp
  have hns : ∀ p x, s.shape p ≠ some x := fun p x h => hnp p (hi.2.2 p x h).1
  refine ⟨fun _ _ f i h => absurd h (hnp _), fun _ _ p l h => absurd h (hns p l), fun l hl => ?_,
    fun f i l h => absurd h (hns _ l), hi, fun q k ⟨ψ, x, hne⟩ => ?_, fun p q l h => absurd h (hns p l)⟩
  · obtain ⟨p, hp, -⟩ := (SState.live_iff s l).mp hl; exact absurd hp (hnp p)
  · simp [SState.toMean, SState.valAt_of_not_mem _ _ (hnp q)] at hne

/-- The frame removed, no label kept: every live label has a holder below. -/
theorem sgood_removeTop {s : SState} (hs : SGood K.dm K.Γ φ s)
    (hno : ∀ x, s.Live x → ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some x) :
    SGood K.dm K.Γ φ s.removeTop := by
  obtain ⟨hi, hlive⟩ := SState.removeTop_rinv hs.acyc hno
  have hsa := hs.acyc.2.2
  have hTF : ∀ ψ, TypedF K.dm K.Γ φ s.removeTop ψ ↔ TypedF K.dm K.Γ φ s ψ := typedF_congr hlive rfl
  refine ⟨fun ψ hψ f i hpi => ?_, fun ψ hψ p l hl => ?_, fun l hl => ?_, fun f i l hl => ?_, hi,
    readsBelow_removeTop hs.fresh, hs.uniq.of_shape fun p l h => (shape_removeTop_some hsa h).1⟩
  · obtain ⟨hp, hf⟩ := (SState.mem_positions_removeTop s _).mp hpi
    rw [SState.valAt_removeTop s hf, tyAt_removeTop s (show f < s.topIdx from hf)]
    exact hs.bind ψ ((hTF ψ).mp hψ) f i hp
  · obtain ⟨hl', hf⟩ := shape_removeTop_some hsa hl
    rw [SState.valAt_removeTop s hf]
    exact hs.holder ψ ((hTF ψ).mp hψ) p l hl'
  · exact hs.held l ((hlive l).mp hl)
  · obtain ⟨hl', hf⟩ := shape_removeTop_some hsa hl
    rw [tyAt_removeTop s (show f < s.topIdx from hf)]
    exact hs.holderTy f i l hl'

/-- The frame removed, the kept label's holder taken first and parked below after, holding the result (a member of the
label's recorded type): `sgood_transfer` with the frame removed between the take and the park. -/
theorem sgood_removePark {s : SState} (hs : SGood K.dm K.Γ φ s) (r : Sem) {k : Nat} (htop : 0 < s.topIdx)
    (hk : s.Live k) (hr : PMem K.dm K.Γ r (s.heldTy k))
    (hno : ∀ x, s.Live x → some k ≠ some x → ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some x) :
    SGood K.dm K.Γ φ ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k) := by
  obtain ⟨hi, hlive⟩ := dropBlockFrame_rinv hs.acyc r (some k) htop (fun _ e => Option.some.inj e ▸ hk) hno
  have e : dropBlockFrame r (some k) s = (s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k := rfl
  rw [e] at hi hlive
  have hsa := hs.acyc.2.2
  obtain ⟨h, hh⟩ := SState.holderOf_of_live hk
  obtain ⟨hval₁, hsh₁, hty₁, hHT₁, hHM₁⟩ := takeLabel_view hh
  have ht1 : (s.takeLabel k).topIdx = s.topIdx := topIdx_envLe (envLe_takeLabel s k)
  have hsa₁ : SState.ShapeAt (s.takeLabel k) := SState.takeLabel_shapeAt hsa k
  have hsaU : SState.ShapeAt (s.takeLabel k).removeTop := SState.removeTop_shapeAt hsa₁
  have hneU : (s.takeLabel k).removeTop.env ≠ [] := by
    intro he
    have h1 : ((s.takeLabel k).removeTop.env).length = (s.takeLabel k).env.length - 1 := List.length_dropLast
    rw [he, (envLe_takeLabel s k).1] at h1
    unfold SState.topIdx at htop
    simp only [List.length_nil] at h1
    omega
  have hHT : ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k).heldTy = s.heldTy := by
    rw [heldTy_pushTempShaped]; exact hHT₁
  have hHM : ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k).heldMem = s.heldMem := by
    rw [heldMem_pushTempShaped]; exact hHM₁
  have hTF : ∀ ψ, TypedF K.dm K.Γ φ ((s.takeLabel k).removeTop.pushTempShaped (fun _ => r) k) ψ ↔
      TypedF K.dm K.Γ φ s ψ := typedF_congr hlive hHT
  refine ⟨fun ψ hψ f i hpi => ?_, fun ψ hψ p l' hl' => ?_, fun l' hl' => ?_, fun f i l' hl' => ?_, hi, ?_, ?_⟩
  · rw [bind_mem_pushTempShaped] at hpi
    obtain ⟨hp, hf⟩ := (SState.mem_positions_removeTop _ _).mp hpi
    rw [SState.takeLabel_positions] at hp
    rw [valAt_pushTempShaped_bind, tyAt_pushTempShaped, SState.valAt_removeTop _ hf,
      tyAt_removeTop _ (show f < (s.takeLabel k).topIdx from hf), hval₁, hty₁]
    split
    · exact .inl (.moved _)
    · exact hs.bind ψ ((hTF ψ).mp hψ) f i hp
  · rw [hHT]
    rcases pushTempShaped_holder hsaU hneU _ k hl' with ⟨-, hsh, hpv⟩ | ⟨rfl, -, hpv⟩
    · obtain ⟨hsh', hf⟩ := shape_removeTop_some hsa₁ hsh
      rw [hsh₁] at hsh'
      split at hsh'
      · cases hsh'
      · rename_i hph
        rw [hpv, SState.valAt_removeTop _ hf, hval₁, if_neg hph]
        exact hs.holder ψ ((hTF ψ).mp hψ) p l' hsh'
    · rw [hpv]; exact hr
  · rw [hHT, hHM]; exact hs.held l' ((hlive l').mp hl')
  · rw [hHT, tyAt_pushTempShaped]
    rcases pushTempShaped_holder hsaU hneU _ k hl' with ⟨-, hsh, -⟩ | ⟨-, hnb, -⟩
    · obtain ⟨hsh', hf⟩ := shape_removeTop_some hsa₁ hsh
      rw [tyAt_removeTop _ (show f < (s.takeLabel k).topIdx from hf), hty₁]
      rw [hsh₁] at hsh'
      split at hsh'
      · cases hsh'
      · exact hs.holderTy f i l' hsh'
    · exact absurd rfl (hnb f i)
  · exact SState.readsBelow_pushTempShaped (readsBelow_removeTop (SState.readsBelow_takeLabel hs.fresh k)) _ _
      (fun _ ⟨_, _, h⟩ => absurd rfl h)
  · exact ((hs.uniq.takeLabel k).of_shape fun p l h => (shape_removeTop_some hsa₁ h).1).pushTempShaped _
      fun q hq => SState.takeLabel_free hs.uniq hsa k q (shape_removeTop_some hsa₁ hq).1

/-- A [Drop] at the pop keeps every label's record. -/
theorem held_dropTop (s : SState) : (dropTop s).heldTy = s.heldTy ∧ (dropTop s).heldMem = s.heldMem := by
  unfold dropTop
  cases topHeld s with
  | some l => exact ⟨heldTy_endLabel s l, heldMem_endLabel s l⟩
  | none =>
    show (letLenders s).heldTy = s.heldTy ∧ (letLenders s).heldMem = s.heldMem
    unfold letLenders
    split
    · exact ⟨heldTy_access _ _ _, heldMem_access _ _ _⟩
    · exact ⟨rfl, rfl⟩

/-- The pop's drops keep the invariant (`sgood_letDrop` at each, its ends checked) and every label's record. -/
theorem dropBinds_sgood : ∀ (n : Nat) {s s' : SState}, SGood K.dm K.Γ φ s → dropBinds K φ n s = some s' →
    SGood K.dm K.Γ φ s' ∧ s'.heldTy = s.heldTy ∧ s'.heldMem = s.heldMem
  | 0, s, s', hs, h => by
    simp only [dropBinds, Option.some.injEq] at h
    subst h; exact ⟨hs, rfl, rfl⟩
  | n + 1, s, s', hs, h => by
    simp only [dropBinds] at h
    split at h
    · rename_i hok
      obtain ⟨hs₂, h1, h2⟩ := dropBinds_sgood n (sgood_letDrop hs hok) h
      exact ⟨hs₂, h1.trans (held_dropTop s).1, h2.trans (held_dropTop s).2⟩
    · cases h

/-- The frame's removal keeps the invariant, given what the pop's ends leave (`SState.ends_hno`) and the kept label's
park holding a member of its recorded type. -/
theorem sgood_dropBlockFrame {s : SState} (hs : SGood K.dm K.Γ φ s) (r : Sem) (keep : Option Nat)
    (hk : ∀ k, keep = some k → s.Live k ∧ PMem K.dm K.Γ r (s.heldTy k))
    (hno : ∀ x, s.Live x → keep ≠ some x → ∃ p ∈ s.positions, p.frameOf < s.topIdx ∧ s.shape p = some x) :
    SGood K.dm K.Γ φ (dropBlockFrame r keep s) := by
  by_cases h0 : 0 < s.topIdx
  · rw [SState.dropBlockFrame_eq]
    cases keep with
    | none => exact sgood_removeTop hs fun x hx => hno x hx (by simp)
    | some k => exact sgood_removePark hs r h0 (hk k rfl).1 (hk k rfl).2 hno
  · obtain ⟨hi, he⟩ := SState.dropBlockFrame_rinv0 hs.acyc r keep (by omega)
    exact sgood_of_env_nil hi he

/-- `fund_popBlockFrame`'s first two conjuncts: the drops (`dropBinds_sgood`), the ends (`foldl_endLabel_sgood`), the
frame's removal (`sgood_dropBlockFrame`, its side condition by holder counting, `SState.ends_hno`, as in
`popBlockFrame_props`); the records kept throughout, so the kept label (the result's own, `blockKeep`) still records the
result's type. -/
theorem popBlockFrame_sgood {isRef : Bool} {start n : Nat} {r : Sem} {R : TyS} {s s' : SState} {keep : Option Nat}
    (hs : SGood K.dm K.Γ φ s) (hg : GoodRes K.dm.read (r, R)) (hl : LabOk K.dm s (r, R))
    (h : popBlockFrame K φ isRef start n r R.label s = some (s', keep)) :
    SGood K.dm K.Γ φ s' ∧ LabOk K.dm s' (r, { R with label := keep }) := by
  unfold popBlockFrame at h
  obtain ⟨s₆, h6, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hends
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hs₆, hT₆, hM₆⟩ := dropBinds_sgood n hs h6
  have hkeep : ∀ k, blockKeep isRef R.label s₆ = some k → R.label = some k ∧ s₆.Live k := by
    intro k hk
    unfold blockKeep at hk
    cases e : R.label with
    | none => simp only [e] at hk; cases hk
    | some k' =>
      simp only [e] at hk
      split at hk
      · rename_i hc; cases hk; exact ⟨rfl, hc.2⟩
      · cases hk
  obtain ⟨hk₇, hno₇⟩ := SState.ends_hno s₆ (fun l => decide ((l ≥ start ∨ (s₆.holderOf l).map Pos.frameOf = some s₆.topIdx) ∧
      some l ≠ blockKeep isRef R.label s₆)) (blockKeep isRef R.label s₆)
      (fun k hk => ⟨(hkeep k hk).2, by simp [hk]⟩)
      (fun x h hPx hkx hh => by
        simp only [hh, Option.map_some, Option.some.injEq, decide_eq_false_iff_not, not_and] at hPx
        exact fun hf => hPx (.inr hf) (fun e => hkx e.symm))
  have hkR : ∀ k, blockKeep isRef R.label s₆ = some k → R.label = some k := fun k hk => (hkeep k hk).1
  generalize List.filter (fun l => decide ((l ≥ start ∨ (s₆.holderOf l).map Pos.frameOf = some s₆.topIdx) ∧
      some l ≠ blockKeep isRef R.label s₆)) s₆.liveLabels = ends at hk₇ hno₇ hends ⊢
  generalize blockKeep isRef R.label s₆ = keep at hk₇ hno₇ hkR ⊢
  have hs₇ : SGood K.dm K.Γ φ (ends.foldl SState.endLabel s₆) := foldl_endLabel_sgood ends hs₆ hends
  have hT₇ := heldTy_foldl_endLabel ends s₆
  have hM₇ := heldMem_foldl_endLabel ends s₆
  have ht₇ : (ends.foldl SState.endLabel s₆).topIdx = s₆.topIdx := topIdx_envLe (envLe_foldl_endLabel ends s₆)
  have hheld : (dropBlockFrame r keep (ends.foldl SState.endLabel s₆)).heldTy = s.heldTy ∧
      (dropBlockFrame r keep (ends.foldl SState.endLabel s₆)).heldMem = s.heldMem := by
    rw [SState.dropBlockFrame_eq]
    cases keep with
    | none => exact ⟨hT₇.trans hT₆, hM₇.trans hM₆⟩
    | some k =>
      refine ⟨?_, ?_⟩
      · rw [heldTy_pushTempShaped]; exact (heldTy_takeLabel _ k).trans (hT₇.trans hT₆)
      · rw [heldMem_pushTempShaped]; exact (heldMem_takeLabel _ k).trans (hM₇.trans hM₆)
  refine ⟨sgood_dropBlockFrame hs₇ r keep (fun k hk => ⟨hk₇ k hk, ?_⟩) (fun x hx hkx => ?_), fun k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := hl k (hkR k hk)
    rw [hT₇, hT₆, h1]
    rw [h1] at h2
    rcases hg with hv | hv | ⟨he, -⟩
    · exact .mem hv
    · simp only at hv; rw [hv]; exact .moved _
    · rw [he] at h2; exact absurd h2 (DataModel.err_mem_false _ _)
  · obtain ⟨p, hp, hf, hsh⟩ := hno₇ x hx hkx
    exact ⟨p, hp, by rw [ht₇]; exact hf, hsh⟩
  · rw [hheld.1, hheld.2]
    exact hl k (hkR k hk)

/-- **The pop of a block's frame keeps the invariant and the result's label** (BLOCK(D187)): the first two conjuncts are
`popBlockFrame_sgood` (lead103: the drops by `sgood_letDrop`, the ends by `foldl_endLabel_sgood`, the frame's removal as
`sgood_transfer` with the frame removed between the take and the park, its hypothesis by holder counting as
`popBlockFrame_props`'s; `heldTy` and `heldMem` are kept throughout). The third is `popBlockFrame_props`. -/
theorem fund_popBlockFrame {isRef : Bool} {start n : Nat} {r : Sem} {R : TyS} {s s' : SState} {keep : Option Nat}
    (hs : SGood K.dm K.Γ φ s) (hg : GoodRes K.dm.read (r, R)) (hl : LabOk K.dm s (r, R)) (hlou : LoU s R.label)
    (h : popBlockFrame K φ isRef start n r R.label s = some (s', keep)) :
    (SGood K.dm K.Γ φ s' ∧ LabOk K.dm s' (r, { R with label := keep })) ∧ LoU s' keep :=
  ⟨popBlockFrame_sgood hs hg hl h, (popBlockFrame_props K φ (fun _ => True) hs.acyc h).2.1⟩

/-- **A block's call keeps the fundamental lemma**, given its arguments' and its body's. -/
theorem fund_blockCall {isRef : Bool} {ds : List DeclInfo} {argsRun : SM (List Res)} {bodyRun : SM Res}
    (hA : ∀ s args s₁, SGood K.dm K.Γ φ s → argsRun s = some (args, s₁) → ArgsGood K φ s₁ args)
    (hB : FundAt K.dm K.Γ φ bodyRun) : FundAt K.dm K.Γ φ (SM.blockCall K φ isRef ds argsRun bodyRun) := by
  intro s s' r hs h
  unfold SM.blockCall at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨args, s₃⟩, h3, ⟨⟨rv, R⟩, s₅⟩, h5, ⟨s₈, keep⟩, h8, h⟩ := h
  simp only [Pure.pure, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨hg, hl, hlou, hs₅⟩ := hB _ _ _ (sgood_pushBlockFrame (hA s args s₃ hs h3) ds) h5
  obtain ⟨⟨hs₈, hl₈⟩, hlou₈⟩ := fund_popBlockFrame hs₅ hg hl hlou h8
  rcases lendSites_eq (if isRef then ((args.filterMap (·.2.label)).flatMap s₃.lent).map fun x => { x with fill := true }
    else []) keep s₈ with e | ⟨k, xs, e⟩ <;> rw [e]
  · exact ⟨hg, hl₈, hlou₈, hs₈⟩
  · exact ⟨hg, fun l hl' => hl₈ l hl', lou_setLent.mpr hlou₈, sgood_setLent hs₈ k xs⟩


/-- A block's argument (`blockArg`): a place read (by move), a borrow (by `&`), an in-place read. -/
theorem fund_blockArg (hc : FundCtx K) (qk : Place × Nat) : Fund K ρ φ (blockArg qk) := by
  unfold blockArg
  split
  · exact fund_place hc _
  · exact fund_borrow hc _
  · intro tl hint s s' r hs h
    rw [runT] at h
    refine fund_erasedS ?_ s s' r hs h
    intro s s' r hs h
    rcases headOf_some' h with ⟨p, -, h⟩ | h
    · exact readPlace_fund_all p true s s' r hs h
    · exact fund_place hc _ false hint s s' r hs h

/-- The block's arguments' runs: a good state, each argument good with its label recording its type (carried across the
later arguments' runs, `runT_heldKeep`), and the earlier labels' records kept. -/
theorem fund_blockArgs_aux (hc : FundCtx K) : ∀ (caps : List (Place × Nat)) (s s₁ : SState) (args : List Res),
    SGood K.dm K.Γ φ s →
    SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) caps s = some (args, s₁) →
    SGood K.dm K.Γ φ s₁ ∧ (∀ a ∈ args, GoodRes K.dm.read a ∧ LabOk K.dm s₁ a) ∧ s.nextLoan ≤ s₁.nextLoan ∧
      ∀ l, l < s.nextLoan → s₁.heldTy l = s.heldTy l ∧ s₁.heldMem l = s.heldMem l
  | [], s, s₁, args, hs, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hs, (fun a ha => by cases ha), Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | qk :: qs, s, s₁, args, hs, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨x, s₂, h2, h⟩ := SM.bind_some h
    obtain ⟨rs, s₃, h3, h⟩ := SM.bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    obtain ⟨hg, hl, hlou, hs₂⟩ := fund_blockArg hc qk false _ s s₂ x hs h2
    have hn₂ : s.nextLoan ≤ s₂.nextLoan :=
      (runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s₂ x (L := fun _ => True) hs.acyc h2).2.2.2.1
    have hk₂ := (runT_heldKeep_blockArg qk h2).2
    obtain ⟨hs₃, hrest, hn₃, hk₃⟩ := fund_blockArgs_aux hc qs s₂ _ rs hs₂ h3
    refine ⟨hs₃, fun a ha => ?_, Nat.le_trans hn₂ hn₃, fun l hl' => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨hg, fun l hl' => ?_⟩
        obtain ⟨e1, e2⟩ := hk₃ l (hlou l hl').2
        rw [e1, e2]; exact hl l hl'
      · exact hrest a ha
    · obtain ⟨e1, e2⟩ := hk₃ l (Nat.lt_of_lt_of_le hl' hn₂)
      obtain ⟨e3, e4⟩ := hk₂ l hl'
      exact ⟨e1.trans e3, e2.trans e4⟩

/-- **A block's arguments leave what its call asks** (`ArgsGood`): the labels live or unread by `blockArgs_props`. -/
theorem fund_blockArgs (hc : FundCtx K) (caps : List (Place × Nat)) (s s₁ : SState) (args : List Res)
    (hs : SGood K.dm K.Γ φ s)
    (h : SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) caps s = some (args, s₁)) :
    ArgsGood K φ s₁ args := by
  obtain ⟨hs₁, ha, -, -⟩ := fund_blockArgs_aux hc caps s s₁ args hs h
  have hl := (blockArgs_props (fun qk L' s s' r hi h =>
    runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s' r hi h) caps hs.acyc h).2.2.2
  exact ⟨hs₁, fun a ha' => ⟨(ha a ha').1, (ha a ha').2, fun y hy => hl a ha' y hy⟩⟩


/-- A call's arguments' runs (`runArgs`, a statement argument on a copy with no label): as `fund_blockArgs_aux`. -/
theorem fund_runArgs_aux (hc : FundCtx K) (stmt : Bool) (fT : TyM) : ∀ (args : List Term), (∀ a ∈ args, Fund K ρ φ a) →
    ∀ (earlier : List Sem) (s s₁ : SState) (rs : List Res), SGood K.dm K.Γ φ s →
    runArgs K ρ φ stmt fT earlier args s = some (rs, s₁) →
    SGood K.dm K.Γ φ s₁ ∧ (∀ a ∈ rs, GoodRes K.dm.read a ∧ LabOk K.dm s₁ a) ∧ s.nextLoan ≤ s₁.nextLoan ∧
      ∀ l, l < s.nextLoan → s₁.heldTy l = s.heldTy l ∧ s₁.heldMem l = s.heldMem l
  | [], _, earlier, s, s₁, rs, hs, h => by
    simp only [runArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hs, (fun a ha => by cases ha), Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | a :: as, ha, earlier, s, s₁, rs, hs, h => by
    simp only [runArgs] at h
    obtain ⟨x, s₂, h1, h2⟩ := SM.bind_some h
    obtain ⟨y, s₃, h3, h4⟩ := SM.bind_some h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    have hx : GoodRes K.dm.read x ∧ LabOk K.dm s₂ x ∧ LoU s₂ x.2.label ∧ SGood K.dm K.Γ φ s₂ ∧
        s.nextLoan ≤ s₂.nextLoan ∧ ∀ l, l < s.nextLoan → s₂.heldTy l = s.heldTy l ∧ s₂.heldMem l = s.heldMem l := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, hnl, r₀, s₀, h0, rfl⟩
      · obtain ⟨hg, hl, hlou, hs₂⟩ := ha a (List.mem_cons_self ..) false _ s s₂ x hs h1
        exact ⟨hg, hl, hlou, hs₂,
          (runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s₂ x (L := fun _ => True) hs.acyc h1).2.2.2.1,
          runT_heldKeep h1⟩
      · obtain ⟨hg, -, -, -⟩ := ha a (List.mem_cons_self ..) false _ _ s₀ r₀ hs h0
        exact ⟨hg, fun l hl => by simp at hl, fun l hl => by simp at hl, hs, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨hg, hl, hlou, hs₂, hn₂, hk₂⟩ := hx
    obtain ⟨hs₃, hrest, hn₃, hk₃⟩ :=
      fund_runArgs_aux hc stmt fT as (fun b hb => ha b (List.mem_cons_of_mem _ hb)) _ s₂ _ y hs₂ h3
    refine ⟨hs₃, fun b hb => ?_, Nat.le_trans hn₂ hn₃, fun l hl' => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨hg, fun l hl' => ?_⟩
        obtain ⟨e1, e2⟩ := hk₃ l (hlou l hl').2
        rw [e1, e2]; exact hl l hl'
      · exact hrest b hb
    · obtain ⟨e1, e2⟩ := hk₃ l (Nat.lt_of_lt_of_le hl' hn₂)
      obtain ⟨e3, e4⟩ := hk₂ l hl'
      exact ⟨e1.trans e3, e2.trans e4⟩

/-- **A sealed block's call's arguments leave what its call asks** (`ArgsGood`; the labels by `runArgs_rinvG`). -/
theorem fund_runArgs (hc : FundCtx K) (stmt : Bool) (fT : TyM) (args : List Term) (ha : ∀ a ∈ args, Fund K ρ φ a)
    (s s₁ : SState) (rs : List Res) (hs : SGood K.dm K.Γ φ s) (h : runArgs K ρ φ stmt fT [] args s = some (rs, s₁)) :
    ArgsGood K φ s₁ rs := by
  obtain ⟨hs₁, hg, -, -⟩ := fund_runArgs_aux hc stmt fT args ha [] s s₁ rs hs h
  have hl := (runArgs_rinvG K ρ φ (fun n => (hc.globals n).2) stmt fT args [] s s₁ rs hs.acyc h).2.2.2
  exact ⟨hs₁, fun a ha' => ⟨(hg a ha').1, (hg a ha').2, fun y hy => hl a ha' y hy⟩⟩


/-- **A call**: the head (a place read in place, or a run), the arguments, then the application: its
result is a member of the type it is given (`callOf_res_mem`, from `ApplyMem.app_mem'`), the state is
`callOfS_sgood`'s, a returned borrow's label is parked (`callOfS_lou`). -/
theorem fund_call (_hc : FundCtx K) {f : Term} {args : List Term} {hd : Bool} (hf : Fund K ρ φ f)
    (hargs : ∀ a ∈ args, Fund K ρ φ a)
    (hsb : ∀ x, blockHead? f = some x → Fund K ρ φ x.1.1 ∧ Fund K ρ φ x.1.2.1) :
    Fund K ρ φ (.call f args hd) := fun tl hint => by
  intro s s' r hs h
  rw [runT] at h
  refine fund_erasedS ?_ s s' r hs h
  intro s₀ s₃ r₀ hs₀ h₀
  cases hbh : blockHead? f with
  | some x =>
    -- a sealed block's call (`SM.blockCall` at its arguments, its body at its codomain): the arguments
    -- (`fund_runArgs`), the frame and [Lend] (`fund_blockCall`), the body's run by `Fund` at the body (`hsb`: the
    -- induction at the measure, the body's `valsOk` from the head's, `Term.valsOk_blockHead`); the codomain is only read
    -- for the body's hint
    rcases x with ⟨⟨body, c, ds⟩, hw⟩
    simp only [hbh] at h₀
    exact fund_blockCall (fun s' rs s₁ hs h => fund_runArgs _hc _ _ args hargs s' s₁ rs hs h)
      (fun s s' r hs h => (hsb _ hbh).1 true _ s s' r hs h) _ _ _ hs₀ h₀
  | none =>
  simp only [hbh] at h₀
  obtain ⟨fv, s₁, h1, h2⟩ := SM.bind_some h₀
  have hfv : GoodRes K.dm.read fv ∧ SGood K.dm K.Γ φ s₁ := by
    rcases headOf_some' h1 with ⟨p, -, h1⟩ | h1
    · obtain ⟨hg, -, -, hs'⟩ := readPlace_fund_all p true s₀ s₁ fv hs₀ h1; exact ⟨hg, hs'⟩
    · rcases RunCtx.headRun_some h1 with h1 | ⟨e, n, -, -, hr⟩
      · obtain ⟨hg, -, -, hs'⟩ := hf false _ s₀ s₁ fv hs₀ h1; exact ⟨hg, hs'⟩
      · subst e; rcases hr with rfl | rfl <;> exact ⟨(_hc.globals n).1, hs₀⟩
  obtain ⟨as, s₂, h3, h4⟩ := SM.bind_some h2
  have hs₂ := runArgsS_pres _ _ args hargs [] s₁ s₂ as hfv.2 h3
  obtain ⟨ht, h5⟩ := open Classical in ite_none_some h4
  obtain ⟨s₄, h6⟩ := callOfS_res h5
  obtain ⟨hlab, hs₃⟩ := callOfS_sgood hs₂ hfv.1 ht.1 h5
  exact ⟨.inl (callOf_res_mem hfv.1 h6), hlab, callOfS_lou hs₂.acyc.2.2 h5, hs₃⟩

end

end Ochr.Meaning.Strict
