import Ochr.Meaning.Steps.MasterMatchInd

/-!
# The match on an inductive NOT at tail, its one-constructor case: the bundle, STATED (lead85, RULING-85-8; docs/31 D428)

`StepMatchInd` (an evaluation of `match p { … }` on a declared inductive, not a tail check) is STATED ONLY: 5,749 covered
runs at the eighty-fifth lead's whole check, 5,348 of them unchecked. This file states its ONE-CONSTRUCTOR case for the
agent that derives it, at the level of `Ochr.evalMatchInd` (whose `curDecl` is not the match's when a positional
projection runs as the match, D81 [Proj]; the projections themselves stay a stated class: the reference does not run the
match there, RULING-85-8, the clause that would make it do so parked on `spine-lead85-proj`).

At a one-constructor declaration the checker's `evalMatchInd` has no entry and no join on any path (D93):
- a constructor value: the one arm runs (`eval … a (if typed then none else E)`, the arm's tail flag the match's);
- an unknown, typed: refined in place (`etaInPlace`), then the match again;
- a neutral (a sealed program, a loan), typed: generalised (`generalizeNeutral`, or its recorded value substituted), then
  the match again;
- an unknown or a neutral, untyped: stuck (no successful run);
- a proof scrutinee: by type (`evalMatchByType`; the proof match's facts).
The reference's `.matchInd` clause at one constructor is `tagOf` (the access for the tag, with its strict test) and the arm
at `tailHint` (`runT_matchInd_one`, PROVED below). The tail match's facts the derivation reuses, each read for whether its
statement covers a match not at tail as it stands (it does: none takes a tail premise): `MatchIndTagG` (the access and the
tag), `ScrutTypeG` (the scrutinee's type), `EtaTailG` (η in place keeps `Pre` and the relation), `GenTailG`
(`generalizeNeutral`), `MatchIndFlagsT` at the procedure's tables (an unerased match's arms unerased).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **What the one-constructor match does to an unknown or a neutral before it runs again** (the checker's own lines of
`evalMatchInd`'s `.abs` and `.sealed`/`.loan` branches at one constructor, typed, up to the recursive call): η in place
(`etaInPlace`); a neutral substituted by its recorded value, or generalised (`generalizeNeutral`); the expected type
substituted alike. Returns the expected type the match runs again at. -/
def matchOneRefine (fuel : Nat) (p : Place) (ty : String) (arms : List (Hint × Term)) (v : Value)
    (expected : Option Value) : M (Option Value) := do
  match v with
  | .abs σ =>
    let (d, ps) ← Ochr.scrutType fuel p ty
    let _ ← Ochr.ctorArms d p arms
    let r ← Ochr.etaInPlace fuel σ d ps
    Ochr.fire .SplitOne fun _ => s!"σ{σ} := {r} (one constructor, in place)"
    expected.mapM (Ochr.substV fuel (.abs σ) r)
  | .sealed _ | .loan _ =>
    if let some r ← Ochr.recordedNeutral v then
      Ochr.substEnv fuel v r true
      expected.mapM (Ochr.substV fuel v r)
    else
      let (d, ps) ← Ochr.scrutType fuel p ty
      let _ ← Ochr.ctorArms d p arms
      let σ ← Ochr.generalizeNeutral fuel p v
      let _ := (d, ps)
      expected.mapM (Ochr.substV fuel v (.abs σ))
  | _ => pure expected

/-- **The checker's one-constructor match, inverted** (CHECKER; PROVED by unfolding `evalMatchInd`,
`Machine.matchOneInvD`; row MI01, the shadow: at every covered one-constructor match not at tail on a direct scrutinee
holding a constructor value, exactly one arm run at the match's depth, of the one arm). At a declaration with one
constructor, a direct scrutinee and no match by type: the access for the tag, then either the constructor value's one arm
(after `scrutType` where typed), or, in a typed run, the content after the access is an unknown or a neutral (untyped, an
unknown or a neutral is stuck: no successful run). The declaration is the state's of that name, read off the
successful `byTypeMatch` (not a proposition: `sort ≠ 0`), with one constructor by the premise on every declaration of the
name (lead86, RULING-86-2: the step has `oneCtor K.Γ ty`, of which the state's declarations are a prefix).
WEAKENED (lead86, RULING-86-1): as lead85 stated it, the second disjunct went on to say the unknown or neutral is refined
(`matchOneRefine`) and the match run again; that is FALSE at a match whose constructor name is `""`, where `scrutType`
skips its name test and may read a declaration with several constructors (the checker then splits and closes off). The
guard `Regress/MatchOneEmptyName.lean` exhibits that state. The re-run is part 3's, to be stated in the UNIFORM form: on
the declaration `scrutType` returns, not on a premise about the name. -/
def MatchOneInvD : Prop :=
  ∀ (n : Nat) (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (E : Option Value) (tail : Bool)
    (st st' : MState) (b : Nat) (v : Value) (T? : Option Value),
    (∀ d, st.inds.find? (·.name == ty) = some d → d.ctors.length = 1) → p.Direct →
    (∀ b' st₁ r, Runs (Ochr.byTypeMatch ty arms) st b' r st₁ → r = false) →
    Runs (Ochr.evalMatchInd (n + 1) typed p ty arms E tail) st b (v, T?) st' →
    ∃ (d : IndDecl) (stA : MState) (bA : Nat),
      st.inds.find? (·.name == ty) = some d ∧ d.sort ≠ 0 ∧ d.ctors.length = 1 ∧
      Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath n p; Ochr.accessNeutralHead n p) st bA () stA ∧
      ((∃ (c : Nat) (h : Hint) (ps fs : List Value) (stS : MState) (carms : List (Hint × Term)) (h' : Hint) (a : Term)
          (bS b₁ : Nat),
        ckContent stA.env p = some (.ind ty c h ps fs) ∧
        (typed = true → ∃ dps, Runs (Ochr.scrutType n p ty) stA bS dps stS) ∧ (typed = false → stS = stA) ∧
        (∃ bC, Runs (Ochr.ctorArms d p arms) stS bC carms stS) ∧ carms[c]? = some (h', a) ∧
        Runs (Ochr.eval n typed a (if typed || !tail then none else E))
          { stS with wantTy := stS.wantHere, tailNext := tail } b₁ (v, T?) st') ∨
       (typed = true ∧ ∃ u : Value,
        ((∃ σ, u = .abs σ) ∨ (∃ t', u = .sealed t') ∨ (∃ l, u = .loan l)) ∧ ckContent stA.env p = some u))

/-- **The reference's match at one constructor and one arm, unfolded** (model; PROVED by unfolding the `.matchInd`
clause: D93, no entry and no join): the access for the tag with its strict test, then the arm at `tailHint`; a proof's tag
runs the arm at a subsingleton and gives `⋆` otherwise; a data tag other than `0` fails. -/
theorem runT_matchInd_one {K : RunCtx} {ρ : Assignment} {φ : Future} (tl : Bool) (H : TyS) (p : Place) (n : String)
    (h : Hint) (a : Term) (s : SState) (hone : oneCtor K.Γ n = true) :
    runT K ρ φ tl H (.matchInd p n [(h, a)]) s =
      SM.erasedIf (K.D.flags (scopeOf s) (.matchInd p n [(h, a)])) (fun s =>
        match SM.guarded (TagOk K φ p) (tagOf K φ p indTag) s with
        | some (tg, s₁) => match tg with
          | .proof => if K.D.subsingleton n = true then runT K ρ φ tl (tailHint tl H) a s₁
            else some ((.proof, .plain (TyM.prop True)), s₁)
          | _ => if tg.asNat = some 0 then runT K ρ φ tl (tailHint tl H) a s₁ else none
        | none => none) s := by
  -- the `.matchInd` clause unfolded: `oneCtor K.Γ n = true` makes `MatchEntryOk K φ false …` trivial, `matchEntry K φ
  -- false …` the identity and the join's `optCheck` pass; `runArm` at `[(h, a)]` runs `a` at `0` and fails above
  rw [runT]
  dsimp only
  congr 1
  funext s'
  have hme : ∀ (s₁ : SState), optCheck (MatchEntryOk K φ false (.matchInd p n [(h, a)]) s₁) = some ⟨⟩ := by
    intro s₁; unfold optCheck; rw [if_pos]; intro e; cases e
  have hent : ∀ (s₁ : SState), matchEntry K φ false (.matchInd p n [(h, a)]) s₁ = (s₁, fun _ s₂ => s₂) := by
    intro s₁; simp [matchEntry]
  have hjo : ∀ (P Q : Prop), optCheck (P ∨ True ∨ Q) = some ⟨⟩ := by
    intro P Q; unfold optCheck; rw [if_pos (.inr (.inl trivial))]
  rcases hg : SM.guarded (TagOk K φ p) (tagOf K φ p indTag) s' with _ | ⟨tg, s₁⟩
  · rfl
  · simp only [bind, Option.bind, hone, Bool.not_true, Bool.and_false, hent]
    rw [hme]
    cases tg with
    | proof =>
      simp only [List.length_singleton, and_true]
      by_cases hss : K.D.subsingleton n = true
      · simp only [hss, if_true, runArm]
        rcases runT K ρ φ tl (tailHint tl H) a s₁ with _ | ⟨r, s₂⟩
        · rfl
        · simp only; rw [hjo]
      · simp only [hss, if_false, Bool.false_eq_true]
    | _ =>
      simp only
      split
      · rename_i c hc
        rw [hc]
        by_cases h0 : c = 0
        · subst h0
          simp only [if_true, runArm]
          rcases runT K ρ φ tl (tailHint tl H) a s₁ with _ | ⟨r, s₂⟩
          · rfl
          · simp only; rw [hjo]
        · rw [if_neg (fun e => h0 (Option.some.inj e))]; simp only [h0, runArm, if_false]; first | rfl | simp [SM.fail]
      · rename_i hc; simp [hc]

/-- **The one-constructor case of the match not at tail** (the STEP's class, the derivation's target; DERIVED on the
constructor-value class by `stepMatchOne_val`, `MasterMatchOneStep.lean`, lead86; STATED for an unknown or a neutral and
by type): `CoreSimK`
at a match on a one-constructor declaration with a direct scrutinee, typed or untyped. Derived from: `MatchOneInvD`
(checker), `MatchIndTagG`, `ScrutTypeG`, `EtaTailG`, `GenTailG`, `MatchIndFlagsT` (reused as they stand), the proof
match's facts (a proof scrutinee), `runT_matchInd_one` (below), and the induction hypothesis at the arm (its closed case:
the arm's hint `if typed then none else E`, and `E` is the match's own hint only in tail position, where the reference's
`tailHint` hands it too; out of tail position an untyped match hands none, `evalCore`'s `.matchInd`). -/
def MatchOneStepG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (m : Nat) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)), p.Direct → oneCtor K.Γ ty = true →
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size)

end Ochr.Meaning.Steps.Form.Master
