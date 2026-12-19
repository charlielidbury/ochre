import Ochr.Meaning.Strict.VOkCongrE
import Ochr.Meaning.Strict.Good
import Ochr.Meaning.DataModel.ReadMember
import Ochr.Meaning.BotWrite
import Ochr.Meaning.Steps.Statements
import Ochr.Meaning.Steps.FrameAccess

/-!
# From the open reading to the closed one at a read (lead141; `vok_close`, L3) and a sub-value (L4)

Two facts move a value from a BINDING (sound at the open reading, `Rel.vok`) into a TEMPORARY (asked the closed
reading): the read of a place (`ReadOutG`) and the borrow (`BorrowLendG`). The closed reading asks more than the open one
only at a successor (its meaning a number), a constructor value (its fields closed and `IndOk`) and through a borrow or
a static loan (`vok_open`'s list). What the reference's strict read gives (`ReadGood`: a closed member of the place's
type, or `⋆` / a type value at `err`) is, of the meaning, `MeanClosed`: whole, and a tree a member of its OWN
declaration at its own record (`DataModel.mem_dat_inv`: the tree records both). Link by link:
- a successor: a whole `S` of a meaning is a number's (`Sem.succ` of anything else is `err` or the partly moved tuple),
  so its predecessor means a number and the successor a number;
- a borrow, a static loan: the meaning is the content's;
- a constructor value: a whole meaning is no `err` (the declaration is found, the record is there); a tree member of
  `D` at `r` has fields fitting their shapes (`DataLib.mem_iff`, `fitsM_get`), each field's meaning `MeanClosed`
  (`meanClosed_of_fitsOne`), so the fields are closed by induction; and `IndOk` asks the tree to be a member of
  `valT`, which is `D` at `r` ONLY IF THE WRITTEN PARAMETERS ARE MEMBERS OF THEIR DECLARED TYPES (`paramsOk`: `valT` is
  strict, `err` otherwise). Membership does NOT give that (the tree records its declaration and its record
  `r = recOf d ps`, but `recOf` is the data model's abstract function of the parameters' meanings: lead141's
  `Option(0).none`, open-sound as first defined, a member of `Option` at `recOf Option [0]`, `IndOk` false), so lead141
  proved the bridge under an extra premise `CloseOk`; the orchestrator's ruling (lead142, 19 December) REDEFINED THE
  READINGS instead: the open reading keeps the parameters' typing (`PsOk`, R1), and `vok_close` reads it off the value;
- a constructor value of a `Prop`-sorted declaration means `⋆`, which says nothing of its fields or of its
  proposition's truth: its fields are read open and its `IndOk` (the truth) asked at EVERY reading (R2, R2'), so closing
  it asks nothing (the checker's [Ctor] builds `⋆` there, Machine.lean's `if proof then .proof`; only a match's
  refinement, `ctorRefinement`, builds a `Prop`-sorted constructor value).
Every other kind's clause does not read `cl`.
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

/-- **What the reference's strict read gives of a meaning**: whole, and a tree a member of its own declaration at its
own record. -/
def MeanClosed (dm : DataModel) (x : Sem) : Prop :=
  x.whole ∧ ∀ d r c gs, x = .dat d r c gs → dm.Mem d r (.dat d r c gs)

theorem meanClosed_of_mem {dm : DataModel} {x : Sem} {U : TyM} (h : x ∈ₛ[dm.read] U) : MeanClosed dm x :=
  ⟨mem_whole (DataModel.read_wholeFields dm) h, fun d r c gs e => by
    subst e; obtain ⟨d', -, hm, rfl⟩ := dm.mem_dat_inv h; exact hm⟩

/-- **The reference's acceptance (`ReadGood`) gives `MeanClosed`**: a member, or `⋆` / a type value at `err`. -/
theorem meanClosed_of_readGood {dm : DataModel} {T : TyM} {x : Sem} (h : ReadGood dm.read T x) : MeanClosed dm x := by
  rcases h with h | ⟨-, ⟨X, rfl⟩ | rfl⟩
  · exact meanClosed_of_mem h
  · exact ⟨by simp [Sem.whole], fun _ _ _ _ e => by cases e⟩
  · exact ⟨by simp [Sem.whole], fun _ _ _ _ e => by cases e⟩

/-- A field fitting its shape among the members is `MeanClosed`. -/
theorem meanClosed_of_fitsOne {dm : DataModel} {s : DataLib.Shape} {f : Sem} (h : DataLib.FitsOneM dm.sig s f) :
    MeanClosed dm f := by
  cases s with
  | leaf B c =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨?_, fun d r c' gs e => absurd e (DataModel.encLeaf_not_dat c b d r c' gs)⟩
    cases c with
    | err => exact nomatch b
    | _ => simp [DataLib.encLeaf, Sem.whole]
  | sub d r =>
    refine ⟨DataLib.mem_whole _ d r f h, fun d' r' c gs e => ?_⟩
    subst e
    obtain ⟨c₀, fs₀, he, -⟩ := (DataLib.mem_iff _ d r _).1 h
    simp only [Sem.dat.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact h
  | prf d r =>
    obtain ⟨rfl, -⟩ := h
    exact ⟨by simp [Sem.whole], fun _ _ _ _ e => by cases e⟩

/-- A whole successor of a meaning is a number's. -/
theorem succ_whole_nat {s : Sem} (h : s.succ.whole) : ∃ n, s = .el0 Nat n := by
  unfold Sem.succ at h
  split at h
  · rename_i n hn; exact ⟨n, Sem.asNat_some hn⟩
  · split at h
    · simp [Sem.whole] at h
    · rename_i hw
      simp only [Sem.whole, List.mem_singleton, forall_eq] at h
      exact absurd h hw


section
variable {K : RunCtx} {ρ : Assignment} {ψ : Future}

/-- Written parameters: the record is read off them, not off the hint. -/
theorem writtenPs_cond {ty : String} {ps : List Value} {d : IndDecl} (hd : K.Γ.find? (·.name == ty) = some d)
    (hw : WrittenPs K ty ps) : (ps.isEmpty && !d.params.isEmpty) = false := by
  rcases hw with hne | hpar
  · cases ps with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  · rw [hpar d hd]; simp

/-- A constructor value of a data declaration with written parameters means its tree at its parameters' record, at
every hint. -/
theorem meanV_ind_written {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} {d : IndDecl}
    (hd : K.Γ.find? (·.name == ty) = some d) (hb : (ps.isEmpty && !d.params.isEmpty) = false)
    (hs : (d.sort == 0) = false) (H : TyS) :
    meanV K ρ ψ H (.ind ty c h ps fs) = .dat d (K.dm.recOf d (meanParams K ρ ψ d 0 [] ps)) c
      (meanFields K ρ ψ d (K.dm.recOf d (meanParams K ρ ψ d 0 [] ps)) c 0 [] fs) := by
  rw [meanV]; simp only [hd, hb, hs, Bool.false_eq_true, ↓reduceIte]; rfl

/-- ... and is typed at its declaration at that record, when the parameters are well-typed. -/
theorem valT_ind_written {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} {d : IndDecl}
    (hd : K.Γ.find? (·.name == ty) = some d) (hb : (ps.isEmpty && !d.params.isEmpty) = false)
    (hp : paramsOk K.dm d (meanParams K ρ ψ d 0 [] ps)) (H : TyS) :
    valT K ρ ψ H (.ind ty c h ps fs) = .plain (K.dm.tyR d (K.dm.recOf d (meanParams K ρ ψ d 0 [] ps))) := by
  simp only [valT, hd, hb, Bool.false_eq_true, ↓reduceIte, if_pos hp]

mutual
/-- **The bridge** (lead141, the design's `vok_close`, lead139's L3; PROVED; lead142: its premise `CloseOk` gone with
the orchestrator's redefinition of the readings): a value sound at the OPEN reading whose meaning (at some hint) is what
the reference's strict read accepts (`MeanClosed`, from `ReadGood`: `meanClosed_of_readGood`) is sound at the CLOSED
reading: see the module doc, link by link. -/
theorem vok_close : ∀ (v : Value) (H : TyS), VOk K ρ ψ false v → MeanClosed K.dm (meanV K ρ ψ H v) →
    VOk K ρ ψ true v
  | .succ w, H, hv, hm => by
    simp only [VOk] at hv ⊢
    rw [meanV] at hm
    obtain ⟨n, hn⟩ := succ_whole_nat hm.1
    refine ⟨vok_close w (.plain TyM.nat) hv.1 ?_, ?_⟩
    · rw [hn]; exact ⟨by simp [Sem.whole], fun _ _ _ _ e => by cases e⟩
    · try intro _
      rw [meanV, hn, Sem.succ_el0]; exact ⟨n + 1, rfl⟩
  | .borrow _ w, H, hv, hm => by
    simp only [VOk] at hv ⊢; rw [meanV] at hm; exact vok_close w H hv hm
  | .gloan _ w, H, hv, hm => by
    simp only [VOk] at hv ⊢; rw [meanV] at hm; exact vok_close w H hv hm
  | .ind ty c h ps fs, H, hv, hm => by
    simp only [VOk] at hv ⊢
    obtain ⟨hps, hfs, hio, hpo⟩ := hv
    cases hd : K.Γ.find? (·.name == ty) with
    | none => exfalso; rw [meanV] at hm; simp only [hd] at hm; exact absurd hm.1 (by simp [Sem.whole])
    | some d =>
      have hpi : propInd K ty = (d.sort == 0) := by simp only [propInd, hd]
      cases hs : (d.sort == 0) with
      | true =>
        -- `Prop`-sorted: its fields read open and its `IndOk` asked at every reading (R2, R2'): nothing to close
        rw [hpi, hs] at hfs hio ⊢
        exact ⟨hps, hfs, hio, hpo⟩
      | false =>
        rw [hpi, hs] at hfs ⊢
        rw [meanV] at hm; simp only [hd] at hm
        split at hm
        · rename_i r hr
          rw [if_neg (by rw [hs]; exact Bool.false_ne_true)] at hm
          have hmem := hm.2 d r c (meanFields K ρ ψ d r c 0 [] fs) rfl
          obtain ⟨c', gs, he, hfit⟩ := (DataLib.mem_iff _ d r _).1 hmem
          simp only [Sem.dat.injEq, true_and] at he
          obtain ⟨hc', hg⟩ := he
          subst hg
          rw [← hc'] at hfit
          refine ⟨hps, vokL_close d r c fs 0 [] _ hfs hfit, ?_, hpo⟩
          intro _ hw H'
          have hb := writtenPs_cond hd hw
          have hr' : K.dm.recOf d (meanParams K ρ ψ d 0 [] ps) = r := by
            rw [if_neg (by rw [hb]; exact Bool.false_ne_true)] at hr; exact Option.some.inj hr
          rw [meanV_ind_written hd hb hs H', valT_ind_written hd hb (hpo d hd hw) H', hr']
          exact ⟨(fun e => nomatch e), (K.dm.mem_tyR d r hs _).2 hmem⟩
        · exact absurd hm.1 (by simp [Sem.whole])
  | .zero, _, h, _ | .unit, _, h, _ | .tNat, _, h, _ | .tUnit, _, h, _ | .sort _, _, h, _
  | .bot, _, h, _ | .proof, _, h, _ | .loan _, _, h, _ | .gfn _, _, h, _ | .abs _, _, h, _
  | .tRef _, _, h, _ | .tEq _ _ _, _, h, _ | .tInd _ _, _, h, _ | .tPi _ _ _, _, h, _
  | .clo _ _ _, _, h, _ | .sealed _, _, h, _ => h
termination_by structural v => v

/-- The fields of a member tree: each closed (`vok_close` at the field's hint, which is its shape's type). -/
theorem vokL_close : ∀ (d : IndDecl) (r : Rec) (c : Nat) (fs : List Value) (i : Nat) (e : List Sem) (n : Nat),
    VOkL K ρ ψ false fs → DataLib.FitsM K.dm.sig d r c i n (e.map Sem.small) (meanFields K ρ ψ d r c i e fs) →
    VOkL K ρ ψ true fs
  | _, _, _, [], _, _, _, _, _ => trivial
  | d, r, c, f :: fs, i, e, 0, _, hfit => by
    rw [meanFields] at hfit; exact absurd hfit (List.cons_ne_nil _ _)
  | d, r, c, f :: fs, i, e, n + 1, hv, hfit => by
    rw [meanFields] at hfit
    obtain ⟨f', fs', he, h1, h2⟩ := hfit
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    refine ⟨vok_close f _ hv.1 (meanClosed_of_fitsOne h1), vokL_close d r c fs (i + 1)
      (e ++ [meanV K ρ ψ (.plain (K.dm.fieldTyR d r c i e)) f]) n hv.2 ?_⟩
    simpa only [List.map_append, List.map_cons, List.map_nil] using h2
termination_by structural _d _r _c fs => fs
end

/-- **The bridge at a value holding no loan** (the form the read and the borrow use; PROVED): open soundness at ONE
future and the reference's acceptance of the meaning at ANOTHER (the read's) give closed soundness
at EVERY future (`vok_of_noLoan`: soundness of a loan-free value does not read the future). -/
theorem vok_close_noLoan (hK : ∀ n, (K.C.global n).2.label = none) {φ₀ φ₁ : Future} {v : Value} {H : TyS}
    (hn : ∀ l, v.hasLoanM l = false) (hv : VOk K ρ φ₀ false v) (hm : MeanClosed K.dm (meanV K ρ φ₁ H v))
    : ∀ ψ', VOk K ρ ψ' true v :=
  vok_of_noLoan hK hn (vok_close v H (vok_of_noLoan hK hn hv φ₁) hm)

/-! ### L4: a sub-value at a path of an open-sound value is open-sound

At the OPEN reading only (lead142): since the readings were redefined (`VOkDef.lean`'s (R2)), a `Prop`-sorted
constructor value's fields are read open at the closed reading too, so a field of a CLOSED-sound value is only
open-sound; the closed form had no consumer (the read and the borrow follow a BINDING's content). -/

/-- One step (`stepV`: through a static loan, a borrow, a successor, a constructor's field, a proof's field). -/
theorem vok_stepV (s : Step) : ∀ (v : Value) {u : Value}, VOk K ρ ψ false v → stepV s v = some u →
    VOk K ρ ψ false u
  | .gloan l w, u, hv, h => by
    have e : stepV s (.gloan l w) = stepV s w := by cases s <;> rfl
    rw [e] at h; simp only [VOk] at hv; exact vok_stepV s w hv h
  | .borrow l w, u, hv, h => by
    cases s with
    | deref => simp only [stepV, Option.some.injEq] at h; subst h; simpa only [VOk] using hv
    | _ => simp [stepV] at h
  | .succ w, u, hv, h => by
    cases s with
    | proj i =>
      cases i with
      | zero => simp only [stepV, Option.some.injEq] at h; subst h; simp only [VOk] at hv; exact hv.1
      | succ _ => simp [stepV] at h
    | _ => simp [stepV] at h
  | .ind t c' hd ps fs, u, hv, h => by
    simp only [VOk] at hv
    cases s with
    | proj i =>
      cases c' with
      | zero => simp only [stepV] at h; exact vokL_getElem? hv.2.1 h
      | succ _ => simp [stepV] at h
    | field g =>
      simp only [stepV] at h
      split at h
      · exact vokL_getElem? hv.2.1 h
      · cases h
    | deref => simp [stepV] at h
  | .proof, u, hv, h => by
    cases s <;> simp [stepV] at h <;> (subst h; simp [VOk])
  | .zero, _, _, h | .unit, _, _, h | .tNat, _, _, h | .tUnit, _, _, h | .sort _, _, _, h | .bot, _, _, h
  | .loan _, _, _, h | .gfn _, _, _, h | .abs _, _, _, h | .tRef _, _, _, h | .tEq _ _ _, _, _, h
  | .tInd _ _, _, _, h | .tPi _ _ _, _, _, h | .clo _ _ _, _, _, h | .sealed _, _, _, h => by
    cases s <;> simp [stepV] at h

/-- **L4** (lead141; PROVED; lead142: at the open reading): a sub-value at a path (`Value.follow`) of an open-sound value
is open-sound (the read of a FIELD of a binding: its content is open-sound, so the field is). -/
theorem vok_follow : ∀ (ss : List Step) (v : Value) {u : Value}, VOk K ρ ψ false v → v.follow ss = some u →
    VOk K ρ ψ false u
  | [], v, u, hv, h => by simp only [Value.follow, Option.some.injEq] at h; subst h; exact hv
  | s :: ss, v, u, hv, h => by
    simp only [Value.follow] at h
    obtain ⟨w, hw, hf⟩ := Option.bind_eq_some_iff.1 h
    exact vok_follow ss w (vok_stepV s v hv hw) hf

end

/-! ### L5: the end transport (`vok_fresh`'s mirror) -/

section
variable {K : RunCtx} {ρ : Assignment}

/-- **The end transport** (lead141, lead139's L5; PROVED): a reference label `m` ENDS (the renaming is unchanged). Every
future `ψ'` of the new family, with `m` set to a value `x` (the ended label's record), is a future of the old family
(`hfam`: `relFam_end` below, at the relation's family), and agrees with `ψ'` at every loan the value holds, since NONE
IS A LOAN OF THE ENDED LABEL (`hnot`). A held value holding a loan of the ended label changes its MEANING at the end
(the fill's end, lead139's class 5): excluded by `hnot`, not this lemma's. -/
theorem vok_end (hK : ∀ n, (K.C.global n).2.label = none) {F F' : Future → Prop} {π : Nat → Nat} {m : Nat} {x : Sem}
    {cl : Bool} {v : Value} (h : ∀ ψ, F ψ → VOk K ρ (fun l => ψ (π l)) cl v)
    (hfam : ∀ ψ', F' ψ' → F (ψ'.upd m x)) (hnot : ∀ l, v.hasLoanM l = true → π l ≠ m) :
    ∀ ψ', F' ψ' → VOk K ρ (fun l => ψ' (π l)) cl v :=
  vok_transport hK h fun ψ' hψ' => ⟨ψ'.upd m x, hfam ψ' hψ', fun l hl => by
    simp only [Future.upd, if_neg (hnot l hl)]⟩

end

end Ochr.Meaning.Strict

namespace Ochr.Meaning.Steps

open Ochr Ochr.Meaning

/-- **The relation's family across an end** (lead141, L5's `hfam` at `RelF ∧ TypedLive`; PROVED from what the end does
to the live labels, taken as hypotheses: `endLabel`'s effect, not unfolded here): if every label live after (`s₂`) was
live before (`s₁`), every label live before other than the ended `m` stays live with the same holder content type,
`m` was live before, and `x` is a whole member of `m`'s holder content type before (the label's record: `Rel.records`), then a future of the
new family with `m` set to `x` is a future of the old one. -/
theorem relFam_end {K : RunCtx} {φ : Future} {s₁ s₂ : SState} {m : Nat} {x : Sem}
    (hlive : ∀ l, s₂.Live l → s₁.Live l) (hkeep : ∀ l, s₁.Live l → l ≠ m → s₂.Live l ∧ holderTy s₂ l = holderTy s₁ l)
    (hmL : s₁.Live m) (hx : x.whole ∧ x ∈ₛ[K.dm.read] holderTy s₁ m) {ψ' : Future} (h : RelF φ s₂ ψ' ∧ TypedLive K s₂ ψ') :
    RelF φ s₁ (ψ'.upd m x) ∧ TypedLive K s₁ (ψ'.upd m x) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · by_cases e : l = m
    · exact absurd (e ▸ hmL) hl
    · simp only [Future.upd, if_neg e]; exact h.1 l fun h₂ => hl (hlive l h₂)
  · by_cases e : l = m
    · subst e; simp only [Future.upd]; exact hx
    · simp only [Future.upd, if_neg e]
      obtain ⟨h₂, hty⟩ := hkeep l hl e
      rw [← hty]; exact h.2 l h₂

/-- **The end moves no other label's holder** (lead142; PROVED): at the reference's end of `m` (`SState.endLabel`: the
holder's shape entry dropped, every meaning re-read at `m`'s final content, `Mean.semEnd`), another label's content
type at its holder is unchanged: the holder is the same (`holderOf_endLabel_ne`: the shape changes only at `m`'s holder,
which holds `m`), and the stored and recorded types are kept (`tyAt_endLabel`, `heldTy_endLabel`). -/
theorem holderTy_endLabel_ne (s : SState) {m l : Nat} (hne : l ≠ m) : holderTy (s.endLabel m) l = holderTy s l := by
  unfold holderTy
  rw [Form.FrameEnd.holderOf_endLabel_ne s (Ne.symm hne)]
  split
  · rw [Strict.tyAt_endLabel]
  · rw [Form.FrameEnd.heldTy_endLabel]
  · rfl

/-- **The relation's family across an ACTUAL end** (lead142, the last link of `relFam_end` unfolded; PROVED): at the
reference's end of a live label `m` (`SState.endLabel`), every hypothesis of `relFam_end` holds: a label live after was
live before (`live_of_endLabel`); a label live before other than `m` stays live (`SState.live_endLabel`) with the same
holder content type (`holderTy_endLabel_ne`: the end moves no other holder); `m`'s record is a whole member of its
holder content type (`hrec`: `Rel.records`' form, at the state before). So a future of the new family with `m` set to
its record is a future of the old one: `vok_end`'s `hfam` at the relation's family, at an actual end. -/
theorem relFam_endLabel {K : RunCtx} {φ : Future} {s : SState} {m : Nat} (hmL : s.Live m)
    (hrec : ∀ l, s.Live l → (s.heldMem l).whole ∧ s.heldMem l ∈ₛ[K.dm.read] holderTy s l) {ψ' : Future}
    (h : RelF φ (s.endLabel m) ψ' ∧ TypedLive K (s.endLabel m) ψ') :
    RelF φ s (ψ'.upd m (s.heldMem m)) ∧ TypedLive K s (ψ'.upd m (s.heldMem m)) :=
  relFam_end (fun _ h₂ => Form.FrameEnd.live_of_endLabel h₂)
    (fun _ hl hne => ⟨SState.live_endLabel hl hne, holderTy_endLabel_ne s hne⟩) hmL (hrec m hmL) h

end Ochr.Meaning.Steps
