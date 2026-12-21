import Ochr.Meaning.Lemmas

/-!
# Hint-independence of a run with a hint-free tail

The hint reaches a run only through the operand of `peek`/`clone`/`inplace`, and there an
embedded value (`.val`, read at the hint) or a constructor term without parameters (`hint.data`).
Since docs/31 D119 the reference hands hints as the typed checker does: out of tail position a `let`'s
or a `;`'s tail, a match's arms and `J`'s transported term run with no hint, whatever the outer hint
is; in tail position (D156) the tails and arms run at the outer hint, as the checker's tail check
hands the goal down, so those cases go by induction on the tail. A term
whose tails read none of these (`Term.tailHintFree`) runs to the same value and state at every
hint; only the result's type component carries the hint. A value is `topHintFree` when the hint
reaches its meaning through no bare constructor and no sealed program with a hint-reading tail.

This is what discharges `HintFree` for a sealed content — a borrow of a closed-off call's
result, `⌈…; peek(*r)⌉`, whose tail is a read — where `Lemmas.hintFree_of_recorded` stops
(docs/31, item 2's residual).
-/

namespace Ochr.Meaning
open Classical

-- `Term.tailHintFree`, `Term.armsHintFree` and `Value.topHintFree` are in `Value.lean` (read by
-- (WF16), `WF.lean`).

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- The value, the result's label and the state of a run, without the rest of the result's type
(the label is read after a borrow-typed non-tail match, D90 [Entry]'s lending). -/
def resVS (x : Res × SState) : Sem × Option Nat × SState := (x.1.1, x.1.2.label, x.2)

theorem Option.bind_none' {α β : Type _} (f : α → Option β) : (none : Option α).bind f = none := rfl
theorem Option.bind_some' {α β : Type _} (a : α) (f : α → Option β) : (some a).bind f = f a := rfl

/-- A continuation that reads only the value and the state of its input keeps the equality of
runs up to the result's type. -/
theorem bind_resVS_congr {o o' : Option (Res × SState)} (ih : o.map resVS = o'.map resVS)
    (f : Res × SState → Option (Res × SState))
    (hf : ∀ x y, resVS x = resVS y → (f x).map resVS = (f y).map resVS) :
    (o.bind f).map resVS = (o'.bind f).map resVS := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some y => simp at ih
  | some x => cases o' with
    | none => simp at ih
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at ih
      simp only [Option.bind]
      exact hf x y ih

/-- The continuations of the run's tail clauses: the value kept, the state transformed. -/
theorem tailCont_ok (g : SState → SState) :
    ∀ x y : Res × SState, resVS x = resVS y →
      (some ((x.1.1, x.1.2), g x.2) : Option (Res × SState)).map resVS
        = (some ((y.1.1, y.1.2), g y.2)).map resVS := by
  intro x y hxy
  simp only [resVS, Prod.mk.injEq] at hxy
  simp only [Option.map_some, resVS, hxy.1, hxy.2.1, hxy.2.2]

/-- A continuation whose result, up to its type but its label, does not depend on its input's
type but its label. -/
theorem tailCont_ok' (f : Res × SState → Option (Res × SState))
    (hf : ∀ (a : Sem) (A B : TyS) (sx : SState), A.label = B.label →
      (f ((a, A), sx)).map resVS = (f ((a, B), sx)).map resVS) :
    ∀ x y, resVS x = resVS y → (f x).map resVS = (f y).map resVS := by
  intro x y hxy
  obtain ⟨⟨a, A⟩, sx⟩ := x
  obtain ⟨⟨b, B⟩, sy⟩ := y
  simp only [resVS, Prod.mk.injEq] at hxy
  obtain ⟨rfl, hl, rfl⟩ := hxy
  exact hf a A B sx hl

/-- A bind whose continuations agree up to the result's type. -/
theorem SM_bind_congr {α : Type 3} (c : SM α) (k k' : α → SM Res) (s : SState)
    (hk : ∀ a s', (k a s').map resVS = (k' a s').map resVS) :
    ((c >>= k) s).map resVS = ((c >>= k') s).map resVS := by
  simp only [Bind.bind, Monad.toBind, instMonadSM]
  cases hcs : c s with
  | none => rfl
  | some x => exact hk x.1 x.2

/-- A statement position keeps the equality of runs up to the result's type. -/
theorem stmtIf_resVS_congr (b : Bool) {x x' : SM Res} {s : SState} (h : (x s).map resVS = (x' s).map resVS) :
    (SM.stmtIf b x s).map resVS = (SM.stmtIf b x' s).map resVS := by
  cases b with
  | false => exact h
  | true =>
    simp only [SM.stmtIf, if_true]
    cases hx : x s <;> cases hx' : x' s <;> simp [hx, hx', resVS] at h ⊢
    exact h.1

/-- An erased or statement position keeps the equality of runs up to the result's type. -/
theorem erasedIf_resVS_congr (fl : Bool × Bool) {x x' : SM Res} {s : SState} (h : (x s).map resVS = (x' s).map resVS) :
    (SM.erasedIf fl x s).map resVS = (SM.erasedIf fl x' s).map resVS := by
  unfold SM.erasedIf
  split
  · -- an erased clause runs on a copy and keeps only whether it ran to `•`: read from its value
    cases hx : x s <;> cases hx' : x' s <;> simp only [hx, hx', Option.map_some, Option.map_none,
      reduceCtorEq, Option.some.injEq] at h ⊢
    rename_i a a'
    obtain ⟨⟨v, T⟩, s₁⟩ := a
    obtain ⟨⟨v', T'⟩, s₁'⟩ := a'
    simp only [resVS, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    cases v <;> rfl
  · exact stmtIf_resVS_congr _ h

/-- An erased match on a proof keeps the equality of its arms' runs up to their types. -/
theorem anyArm_resVS {n : Nat} {f g : Nat → SM Res} {s : SState}
    (h : ∀ c, (f c s).map resVS = (g c s).map resVS) :
    (SM.anyArm n f s).map resVS = (SM.anyArm n g s).map resVS := by
  have key : ∀ c, SM.ranProof (f c s) = SM.ranProof (g c s) ∧
      ((f c s).map fun x => ((x.1.1, { x.1.2 with label := none }), s)).map resVS =
      ((g c s).map fun x => ((x.1.1, { x.1.2 with label := none }), s)).map resVS := by
    intro c
    have hc := h c
    cases hf : f c s with
    | none => cases hg : g c s with
      | none => simp
      | some y => rw [hf, hg] at hc; cases hc
    | some x => cases hg : g c s with
      | none => rw [hf, hg] at hc; cases hc
      | some y =>
        rw [hf, hg] at hc
        obtain ⟨⟨v, R⟩, s₁⟩ := x
        obtain ⟨⟨v', R'⟩, s₂⟩ := y
        simp only [Option.map_some, Option.some.injEq, resVS, Prod.mk.injEq] at hc
        obtain ⟨rfl, -, -⟩ := hc
        cases v <;> simp [resVS, SM.ranProof]
  unfold SM.anyArm
  have hp : (fun c => SM.ranProof (f c s)) = (fun c => SM.ranProof (g c s)) := funext fun c => (key c).1
  rw [hp]
  split
  · rename_i c _; exact (key c).2
  · rfl

/-- A strict-end test (ruling (A)) before a continuation keeps the equality of runs up to the
result's type: the test reads only the state. -/
theorem optCheck_bind_resVS.{u} {P : Prop} {f g : PUnit.{u+1} → Option (Res × SState)}
    (h : ∀ x, (f x).map resVS = (g x).map resVS) :
    ((optCheck.{u} P).bind f).map resVS = ((optCheck.{u} P).bind g).map resVS := by
  unfold optCheck; split
  · exact h _
  · rfl

/-- A strict-end test (ruling (A)) as an `if` before a result: the test reads only the state. -/
theorem ite_map_resVS {c : Prop} [Decidable c] {x y : Res × SState} (h : resVS x = resVS y) :
    (if c then some x else none).map resVS = (if c then some y else none).map resVS := by
  split
  · simp only [Option.map_some, h]
  · rfl

/-! ## A block's body has the hint-free tails of its match (lead101)

The block's body is its match with arms selected and places renamed (`Ochr.blockBody`); neither changes a tail's
form, so a match whose tails read no hint has a body whose tails read none. -/

mutual
theorem tailHintFree_mapFreePlace (Γ : List IndDecl) (f : Nat → Place → Place) :
    ∀ (c : Nat) (t : Term), (t.mapFreePlace f c).tailHintFree Γ = t.tailHintFree Γ
  | c, .letIn _ _ u => by
    simp only [Term.mapFreePlace, Term.tailHintFree]; exact tailHintFree_mapFreePlace Γ f (c + 1) u
  | c, .seq _ u => by simp only [Term.mapFreePlace, Term.tailHintFree]; exact tailHintFree_mapFreePlace Γ f c u
  | c, .matchNat _ z u => by
    simp only [Term.mapFreePlace, Term.tailHintFree, tailHintFree_mapFreePlace Γ f c z, tailHintFree_mapFreePlace Γ f c u]
  | c, .matchInd _ _ as => by
    simp only [Term.mapFreePlace, Term.tailHintFree]; exact armsHintFree_mapFreePlaceArms Γ f c as
  | c, .ctor _ _ _ ps _ => by cases ps <;> simp [Term.mapFreePlace, Term.tailHintFree, Term.mapFreePlaceList]
  | c, .prim n as => by
    match as with
    | [] => rfl
    | [a] => cases a <;> simp [Term.mapFreePlace, Term.tailHintFree, Term.mapFreePlaceList]
    | _ :: _ :: _ => simp [Term.mapFreePlace, Term.tailHintFree, Term.mapFreePlaceList]
  | _, .place _ => rfl
  | _, .borrow _ => rfl
  | _, .assign _ _ => rfl
  | _, .const _ => rfl
  | _, .val _ => rfl
  | _, .sort _ => rfl
  | _, .pi _ _ _ => rfl
  | _, .fix _ _ _ _ _ _ => rfl
  | _, .call _ _ _ => rfl
  | _, .nat => rfl
  | _, .zero => rfl
  | _, .succ _ => rfl
  | _, .unit => rfl
  | _, .tt => rfl
  | _, .eq _ _ _ => rfl
  | _, .cong _ _ => rfl
  | _, .ref _ => rfl
  | _, .id _ _ _ => rfl
  | _, .ascribe _ _ => rfl
  | _, .tind _ _ => rfl
termination_by structural _ t => t

theorem armsHintFree_mapFreePlaceArms (Γ : List IndDecl) (f : Nat → Place → Place) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.armsHintFree Γ (Term.mapFreePlaceArms f c as) = Term.armsHintFree Γ as
  | _, [] => rfl
  | c, (_, a) :: as => by
    simp only [Term.mapFreePlaceArms, Term.armsHintFree, tailHintFree_mapFreePlace Γ f c a,
      armsHintFree_mapFreePlaceArms Γ f c as]
termination_by structural _ as => as
end

mutual
theorem tailHintFree_selectArms (Γ : List IndDecl) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (t : Term), t.tailHintFree Γ = true → (t.selectArms sel c).tailHintFree Γ = true
  | c, .matchInd p ty as, h => by
    simp only [Term.tailHintFree] at h
    simp only [Term.selectArms]
    split
    · split
      · rename_i a ha; exact tailHintFree_selectArmsNth Γ sel c _ as a ha h
      · simp only [Term.tailHintFree]; exact armsHintFree_selectArmsArms Γ sel c as h
    · simp only [Term.tailHintFree]; exact armsHintFree_selectArmsArms Γ sel c as h
  | c, .matchNat p z u, h => by
    simp only [Term.tailHintFree, Bool.and_eq_true] at h
    simp only [Term.selectArms]
    split
    · exact tailHintFree_selectArms Γ sel c u h.2
    · simp only [Term.tailHintFree, Bool.and_eq_true]
      exact ⟨tailHintFree_selectArms Γ sel c z h.1, tailHintFree_selectArms Γ sel c u h.2⟩
  | c, .letIn _ _ u, h => by
    simp only [Term.selectArms, Term.tailHintFree] at h ⊢; exact tailHintFree_selectArms Γ sel (c + 1) u h
  | c, .seq _ u, h => by
    simp only [Term.selectArms, Term.tailHintFree] at h ⊢; exact tailHintFree_selectArms Γ sel c u h
  | c, .ctor _ _ _ ps _, h => by cases ps <;> simp_all [Term.selectArms, Term.tailHintFree, Term.selectArmsList]
  | c, .prim n as, h => by
    match as with
    | [] => exact h
    | [a] => cases a <;> simp_all [Term.selectArms, Term.tailHintFree, Term.selectArmsList]
    | _ :: _ :: _ => simp_all [Term.selectArms, Term.tailHintFree, Term.selectArmsList]
  | _, .place _, _ => rfl
  | _, .borrow _, _ => rfl
  | _, .assign _ _, _ => rfl
  | _, .const _, _ => rfl
  | _, .sort _, _ => rfl
  | _, .pi _ _ _, _ => rfl
  | _, .fix _ _ _ _ _ _, _ => rfl
  | _, .call _ _ _, _ => rfl
  | _, .nat, _ => rfl
  | _, .zero, _ => rfl
  | _, .succ _, _ => rfl
  | _, .unit, _ => rfl
  | _, .tt, _ => rfl
  | _, .eq _ _ _, _ => rfl
  | _, .cong _ _, _ => rfl
  | _, .ref _, _ => rfl
  | _, .id _ _ _, _ => rfl
  | _, .ascribe _ _, _ => rfl
  | _, .tind _ _, _ => rfl
  | _, .val _, h => h
termination_by structural _ t => t

theorem tailHintFree_selectArmsNth (Γ : List IndDecl) (sel : Place → Option (Option Nat)) :
    ∀ (c k : Nat) (as : List (Hint × Term)) (a : Term), Term.selectArmsNth sel c k as = some a →
      Term.armsHintFree Γ as = true → a.tailHintFree Γ = true
  | c, 0, (_, b) :: _, a, ha, h => by
    simp only [Term.selectArmsNth, Option.some.injEq] at ha
    subst ha
    simp only [Term.armsHintFree, Bool.and_eq_true] at h
    exact tailHintFree_selectArms Γ sel c b h.1
  | c, k + 1, _ :: as, a, ha, h => by
    simp only [Term.selectArmsNth] at ha
    simp only [Term.armsHintFree, Bool.and_eq_true] at h
    exact tailHintFree_selectArmsNth Γ sel c k as a ha h.2
  | _, 0, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
  | _, _ + 1, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
termination_by structural _ _ as => as

theorem armsHintFree_selectArmsArms (Γ : List IndDecl) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.armsHintFree Γ as = true →
      Term.armsHintFree Γ (Term.selectArmsArms sel c as) = true
  | _, [], h => h
  | c, (_, a) :: as, h => by
    simp only [Term.selectArmsArms, Term.armsHintFree, Bool.and_eq_true] at h ⊢
    exact ⟨tailHintFree_selectArms Γ sel c a h.1, armsHintFree_selectArmsArms Γ sel c as h.2⟩
termination_by structural _ as => as
end

theorem tailHintFree_blockBody (Γ : List IndDecl) (split : List (Place × Option Nat)) (caps : List (Place × Nat))
    (mt : Term) (h : mt.tailHintFree Γ = true) : (Ochr.blockBody split caps mt).tailHintFree Γ = true := by
  unfold Ochr.blockBody Ochr.blockSel
  rw [tailHintFree_mapFreePlace]
  split
  · exact h
  · exact tailHintFree_selectArms Γ _ 0 mt h

/-- **A block's call at two body runs that agree up to `resVS`** agrees up to `resVS`: the pop reads the body's
value, label and state only. -/
theorem blockCall_resVS {isRef : Bool} {ds : List DeclInfo} {argsRun : SM (List Res)} {bodyRun bodyRun' : SM Res}
    {s : SState} (hB : ∀ s, (bodyRun s).map resVS = (bodyRun' s).map resVS) :
    (SM.blockCall K φ isRef ds argsRun bodyRun s).map resVS = (SM.blockCall K φ isRef ds argsRun bodyRun' s).map resVS := by
  unfold SM.blockCall
  simp only [Bind.bind]
  cases argsRun s with
  | none => rfl
  | some x =>
    obtain ⟨args, s₃⟩ := x
    simp only [Option.bind_some']
    have h := hB (pushBlockFrame ds args s₃)
    revert h
    generalize pushBlockFrame ds args s₃ = s₄
    intro h
    cases e : bodyRun s₄ with
    | none =>
      rw [e] at h
      cases e' : bodyRun' s₄ with
      | none => rfl
      | some y => rw [e'] at h; cases h
    | some y =>
      rw [e] at h
      cases e' : bodyRun' s₄ with
      | none => rw [e'] at h; cases h
      | some y' =>
        rw [e'] at h
        obtain ⟨⟨rv, R⟩, s₅⟩ := y
        obtain ⟨⟨rv', R'⟩, s₅'⟩ := y'
        simp only [Option.map_some, Option.some.injEq, resVS, Prod.mk.injEq] at h
        obtain ⟨rfl, hl, rfl⟩ := h
        simp only [Option.bind_some']
        rw [hl]
        cases popBlockFrame K φ isRef _ _ rv R'.label s₅ with
        | none => rfl
        | some z => rfl

mutual
/-- **A run with a hint-free tail reads no hint**: same value, same state at every hint. -/
theorem runT_hintIndep : ∀ (tl : Bool) (t : Term), Term.tailHintFree K.Γ t = true → ∀ (h h' : TyS) (s : SState),
    (runT K ρ φ tl h t s).map resVS = (runT K ρ φ tl h' t s).map resVS
  | tl, .letIn x u w, ht, h, h', s => by
    -- in tail position the tail runs at the `let`'s own hint (docs/31 D156), out of it at none
    simp only [Term.tailHintFree] at ht
    rw [runT, runT]
    refine erasedIf_resVS_congr _ ?_
    cases hu : runT K ρ φ false (.plain .err) u s with
    | none => simp only [Bind.bind, hu, Option.bind_none', Option.map_none]
    | some x =>
      obtain ⟨⟨v, T⟩, s₁⟩ := x
      simp only [Bind.bind, hu, Option.bind_some']
      exact bind_resVS_congr (runT_hintIndep tl w ht (tailHint tl h) (tailHint tl h') _) _
        (tailCont_ok' _ (fun _ _ _ _ hl => ite_map_resVS (by simp only [resVS, hl])))
  | tl, .seq u w, ht, h, h', s => by
    simp only [Term.tailHintFree] at ht
    rw [runT, runT]
    refine erasedIf_resVS_congr _ ?_
    cases hu : runT K ρ φ false (.plain .err) u s with
    | none => simp only [Bind.bind, Monad.toBind, instMonadSM, hu]
    | some x =>
      simp only [Bind.bind, Monad.toBind, instMonadSM, hu]
      cases hg : SM.guardMod (DiscardOk K φ x.1.2) (discardEnd x.1.2) x.2 with
      | none => rfl
      | some y =>
        obtain ⟨_, s₂⟩ := y
        exact runT_hintIndep tl w ht (tailHint tl h) (tailHint tl h') _
  | tl, .matchNat p z u, ht, h, h', s => by
    simp only [Term.tailHintFree, Bool.and_eq_true] at ht
    rw [runT, runT]
    refine erasedIf_resVS_congr _ ?_
    cases hc : SM.guarded (TagOk K φ p) (tagOf K φ p natTag) s with
    | none => simp only [Bind.bind, hc, Option.bind_none', Option.map_none]
    | some x =>
      obtain ⟨tg, s₁⟩ := x
      simp only [Bind.bind, hc, Option.bind_some']
      by_cases hb : tl = false
      · -- the block's call (lead101): D188's goal rule runs the body at the match's hint; the body has the match's
        -- hint-free tails (`tailHintFree_blockBody`), so its runs at the two hints agree up to `resVS` (the IH at
        -- `blockBodyOf`, the measure), and so does the block's call (`blockCall_resVS`)
        simp only [if_pos hb]
        split
        · refine optCheck_bind_resVS fun _ => ?_
          have _hw : 2 * wt (blockBodyOf K φ s₁ (.matchNat p z u)) + 0 < 2 * (wt z + wt u + 4) + (if tl = true then 0 else 1) := by
            have := wt_blockBodyOf_le K φ s₁ (.matchNat p z u); simp only [wt] at this; simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
          exact blockCall_resVS K φ fun s₄ => runT_hintIndep true (blockBodyOf K φ s₁ (.matchNat p z u))
            (tailHintFree_blockBody K.Γ _ _ _ (by simp only [Term.tailHintFree, Bool.and_eq_true]; exact ht)) h h' s₄
        · rfl
      simp only [if_neg hb]
      split <;> rename_i heq <;> (try simp only [heq])
      all_goals first
        | rfl
        | exact bind_resVS_congr (runT_hintIndep tl z ht.1 (tailHint tl h) (tailHint tl h') _) _
            (tailCont_ok' _ (fun _ _ _ _ hl => optCheck_bind_resVS fun _ => by simp only [Option.map_some, resVS, hl]))
        | exact bind_resVS_congr (runT_hintIndep tl u ht.2 (tailHint tl h) (tailHint tl h') _) _
            (tailCont_ok' _ (fun _ _ _ _ hl => optCheck_bind_resVS fun _ => by simp only [Option.map_some, resVS, hl]))
  | tl, .matchInd p ty arms, ht, h, h', s => by
    simp only [Term.tailHintFree] at ht
    rw [runT, runT]
    refine erasedIf_resVS_congr _ ?_
    cases hc : SM.guarded (TagOk K φ p) (tagOf K φ p indTag) s with
    | none => simp only [Bind.bind, hc, Option.bind_none', Option.map_none]
    | some x =>
      obtain ⟨tg, s₁⟩ := x
      simp only [Bind.bind, hc, Option.bind_some']
      by_cases hb : tl = false ∧ tg.isProof = false ∧ oneCtor K.Γ ty = false
      · -- the block's call at two hints (lead101), as `.matchNat` above
        have _htl := hb.1
        simp only [if_pos hb]
        split
        · refine optCheck_bind_resVS fun _ => ?_
          have _hw : 2 * wt (blockBodyOf K φ s₁ (.matchInd p ty arms)) + 0 < 2 * (wtA arms + 4) + (if tl = true then 0 else 1) := by
            have := wt_blockBodyOf_le K φ s₁ (.matchInd p ty arms); simp only [wt] at this; simp only [_htl, Bool.false_eq_true, ↓reduceIte]; omega
          exact blockCall_resVS K φ fun s₄ => runT_hintIndep true (blockBodyOf K φ s₁ (.matchInd p ty arms))
            (tailHintFree_blockBody K.Γ _ _ _ (by simp only [Term.tailHintFree]; exact ht)) h h' s₄
        · rfl
      simp only [if_neg hb]
      split <;> rename_i heq <;> (try simp only [heq])
      all_goals first
        | rfl
        | exact bind_resVS_congr (runArm_hintIndep tl arms ht _ (tailHint tl h) (tailHint tl h') _) _
            (tailCont_ok' _ (fun _ _ _ _ hl => optCheck_bind_resVS fun _ => by simp only [Option.map_some, resVS, hl]))
        | (split <;> (try split) <;> first | rfl | exact anyArm_resVS fun c => runArm_hintIndep tl arms ht c (tailHint tl h) (tailHint tl h') _)
  | tl, .ctor ty c hd ps args, ht, h, h', s => by
    simp only [Term.tailHintFree] at ht
    rw [runT, runT]
    refine erasedIf_resVS_congr _ ?_
    cases hfind : K.Γ.find? (·.name == ty) with
    | none => simp only [hfind]
    | some d =>
      rw [hfind] at ht
      -- the record known before the fields does not read the hint: the parameters are written,
      -- or there are none
      have hrh : (!ps.isEmpty || d.params.isEmpty) = true := by simpa using ht
      simp only [hfind, hrh, if_true]
  | tl, .val v, ht, h, h', s => by
    -- a value the reference tests at the hint (docs/31 D396) is not hint-free
    simp only [Term.tailHintFree, Bool.and_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨ht, hnt⟩ := ht
    have e := meanV_hintIndep v ht h h'
    by_cases hc : K.curVal v = true
    · rw [runT_val_cur _ _ _ _ _ _ hc, runT_val_cur _ _ _ _ _ _ hc]
    replace hc : K.curVal v = false := by simpa using hc
    rw [runT_val_def' (hv := hc), runT_val_def' (hv := hc), e]
    cases v with
    | ind ty c hd ps fs =>
      -- the strict test reads the type, which the hint reaches only at a bare constructor of a
      -- parametrised type (not hint-free) or where the meaning is `err` (no test: a failure)
      simp only [strictVal]
      by_cases he : meanV K ρ φ h' (.ind ty c hd ps fs) = .err
      · simp only [he, if_true]
      · simp only [he, if_false]
        have hT : valT K ρ φ h (.ind ty c hd ps fs) = valT K ρ φ h' (.ind ty c hd ps fs) := by
          cases hfd : K.Γ.find? (·.name == ty) with
          | none => exact absurd (by simp only [meanV, hfd]) he
          | some d =>
            cases ps with
            | nil =>
              simp only [Value.topHintFree, hfd] at ht
              simp only [valT, hfd, ht, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
            | cons p ps => simp only [valT, hfd, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false]
        rw [hT]
    | clo => simp only [strictVal]; split <;> simp only [Option.map_none, Option.map_some, resVS]
    | sealed | proof => simp [Value.hintTested] at hnt
    -- a type value is typed by its own universe, read off its meaning (the twelfth change, D398): no hint
    | tNat | tUnit | tEq | tRef | tPi | sort | tInd =>
      rw [valT_tyUniv _ (by rfl), valT_tyUniv _ (by rfl), e]
    | _ => simp only [strictVal, pure, Option.map_some, resVS]
  | tl, .prim n args, ht, h, h', s => by
    -- only `peek`/`clone` of a place are tail-hint-free primitives, and those read no hint
    rcases args with _ | ⟨u, _ | ⟨u2, rest⟩⟩
    · simp [Term.tailHintFree] at ht
    · cases u <;> first
        | (simp only [Term.tailHintFree, Bool.or_eq_true, beq_iff_eq] at ht
           rcases ht with rfl | rfl <;> simp only [runT])
        | (simp [Term.tailHintFree] at ht)
    · simp [Term.tailHintFree] at ht
  | tl, .place p, _, h, h', s => by simp only [runT]
  | tl, .borrow p, _, h, h', s => by simp only [runT]
  | tl, .assign p t, _, h, h', s => by simp only [runT]
  | tl, .const n, _, h, h', s => by simp only [runT]
  | tl, .sort l, _, h, h', s => by simp only [runT]
  | tl, .pi hs ds c, _, h, h', s => by
    first | rfl | (rw [runT, runT]) | (rw [runT, runT]; rfl)
  | tl, .fix sf hs ds c dec b, _, h, h', s => by
    first | rfl | (rw [runT, runT]) | (rw [runT, runT]; rfl)
  | tl, .call f args hd, _, h, h', s => by simp only [runT]
  | tl, .nat, _, h, h', s => by simp only [runT]
  | tl, .zero, _, h, h', s => by simp only [runT]
  | tl, .succ t, _, h, h', s => by simp only [runT]
  | tl, .unit, _, h, h', s => by simp only [runT]
  | tl, .tt, _, h, h', s => by simp only [runT]
  | tl, .eq A t u, _, h, h', s => by simp only [runT]
  | tl, .cong f hh, _, h, h', s => by simp only [runT]
  | tl, .ref A, _, h, h', s => by simp only [runT]
  | tl, .id A t u, _, h, h', s => by simp only [runT]
  | tl, .ascribe t A, _, h, h', s => by simp only [runT]
  | tl, .tind n args, _, h, h', s => by simp only [runT]
termination_by tl t _ _ _ _ => 2 * wt t + (if tl then 0 else 1)
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runArm_hintIndep : ∀ (tl : Bool) (arms : List (Hint × Term)), Term.armsHintFree K.Γ arms = true →
    ∀ (c : Nat) (h h' : TyS) (s : SState),
    (runArm K ρ φ tl h c arms s).map resVS = (runArm K ρ φ tl h' c arms s).map resVS
  | _, [], _, c, h, h', s => by simp only [runArm]
  | tl, (x, t) :: rest, ha, c, h, h', s => by
    simp only [Term.armsHintFree, Bool.and_eq_true] at ha
    simp only [runArm]
    split
    · exact runT_hintIndep tl t ha.1 h h' s
    · exact runArm_hintIndep tl rest ha.2 (c - 1) h h' s
termination_by tl arms _ _ _ _ _ => 2 * wtA arms + (if tl then 0 else 1) + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

/-- **A top-hint-free value means the same at every hint.** -/
theorem meanV_hintIndep : ∀ (v : Value), Value.topHintFree K.Γ v = true → ∀ (h h' : TyS),
    meanV K ρ φ h v = meanV K ρ φ h' v
  | .borrow l w, hv, h, h' => by
    simp only [Value.topHintFree] at hv
    rw [meanV, meanV]
    exact meanV_hintIndep w hv h h'
  | .gloan l w, hv, h, h' => by
    simp only [Value.topHintFree] at hv
    rw [meanV, meanV]
    exact meanV_hintIndep w hv h h'
  | .sealed t, hv, h, h' => by
    simp only [Value.topHintFree] at hv
    rw [meanV, meanV]
    show (match runT K ρ φ false h t (emptyState _) with
        | some ((v, _), _) => (open Classical in if v.whole then v else .err) | none => .err)
      = (match runT K ρ φ false h' t (emptyState _) with
        | some ((v, _), _) => (open Classical in if v.whole then v else .err) | none => .err)
    have := runT_hintIndep false t hv h h' (emptyState 0)
    cases hr : runT K ρ φ false h t (emptyState 0) <;>
      cases hr' : runT K ρ φ false h' t (emptyState 0) <;>
      simp [hr, hr', resVS] at this ⊢
    · rw [this.1]
  | .ind ty c hd ps fs, hv, h, h' => by
    simp only [meanV]
    cases ps with
    | nil =>
      simp only [Value.topHintFree] at hv
      split
      · next d hd' =>
        rw [hd'] at hv
        simp [hv]
      · rfl
    | cons p ps => simp
  | .zero, _, _, _ => by simp only [meanV]
  | .unit, _, _, _ => by simp only [meanV]
  | .gfn _, _, _, _ => by simp only [meanV]
  | .clo _ _ _, _, _, _ => by simp only [meanV]
  | .loan _, _, _, _ => by simp only [meanV]
  | .bot, _, _, _ => by simp only [meanV]
  | .abs _, _, _, _ => by simp only [meanV]
  | .proof, _, _, _ => by simp only [meanV]
  | .tNat, _, _, _ => by simp only [meanV]
  | .tUnit, _, _, _ => by simp only [meanV]
  | .tEq _ _ _, _, _, _ => by simp only [meanV]
  | .tRef _, _, _, _ => by simp only [meanV]
  | .tPi _ _ _, _, _, _ => by simp only [meanV]
  | .sort _, _, _, _ => by simp only [meanV]
  | .tInd _ _, _, _, _ => by simp only [meanV]
  | .succ _, _, _, _ => by simp only [meanV]
termination_by v _ _ _ => 2 * wtV v + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))
end

/-- `runT_hintIndep` at a position that is not a tail. -/
theorem run_hintIndep (t : Term) (ht : Term.tailHintFree K.Γ t = true) (h h' : TyS) (s : SState) :
    (run K ρ φ h t s).map resVS = (run K ρ φ h' t s).map resVS :=
  runT_hintIndep K ρ φ false t ht h h' s

end

end Ochr.Meaning
