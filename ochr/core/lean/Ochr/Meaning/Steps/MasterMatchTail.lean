import Ochr.Meaning.Steps.MasterMatchOneStep
import Ochr.Meaning.Steps.MasterBlock
import Ochr.Meaning.Steps.Machine.StaticJoinKeep
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge

/-!
# The match on several constructors IN TAIL POSITION, on a constructor value (lead107)

The largest class of matches on the suite. Neither side makes a block here (D183 is the non-tail match): the checker
runs the arm of the tag in place inside `joinDrop` (D84: the join's drops after it; `evalMatchInd`'s `else if tail`
branch), the reference the same (`runT true` at `.matchInd`: the arm at the match's hint, then `JoinDropOk` and
`joinDrop` at the places moved after the access; `runT_matchSev_val`, PROVED).

* the checker's inversion: `Machine.matchValInv_sevTail` (PROVED, `Machine/MatchOneInv.lean`) and `joinDrop`'s
  (`runs_joinDrop_inv`, PROVED, here, restored from 53d75f3c4's `Machine/MatchSevInv.lean`);
* the step `stepMatchTailSev_val`: DERIVED from `MatchIndTagG` (the scrutinee's tag) and `JoinDropG` (the join's drops),
  with `TypedKeptG`, `ValsCongrA`, `MachineClean`, `Strict.FundCtx` as every derived step. It is the tail class of the
  step deleted at the merge (`stepMatchSev_val`/`sevVal_coreK`, 53d75f3c4), whose other class (out of tail position)
  is now the block's (`Steps/MasterBlock.lean`). What it used and the tail class does not: `ScrutTypeG` (a tail run is
  never type-checking: `CoreSimK`'s own premise), `MatchEntryG`/`EntryKeepsG`/`NoLendAt` (the non-tail entry and its
  lending, deleted with `matchEntry`), `MatchValAt`'s access clause (an untyped run past the access is at a constructor
  value or fails: the inversion gives it).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **`evalCore` at a match on a number** (PROVED by unfolding, as `runs_evalCore_matchInd`): `evalMatch` one fuel
lower, handed the hint untyped, at the state's tail flag. -/
theorem runs_evalCore_matchNat {m : Nat} {typed : Bool} {p : Place} {z u : Term} {hint given : Option Value}
    {st st' : MState} {bh : Nat} {r : Value × Option Value}
    (h : Runs (Ochr.evalCore (m + 1) typed (.matchNat p z u) hint given) st bh r st') :
    ∃ b, Runs (Ochr.evalMatch m typed p z u (if typed then none else hint) st.curTail) st b r st' := by
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h₁⟩ := Runs.tick_bind h
  clear h
  obtain ⟨want, s₁, b₂, hw, h₂⟩ := Runs.bind_inv (runs_get_bind.mp h₁)
  clear h₁
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1 hw2
  simp only [Term.placeOperand?] at h₂
  exact ⟨b₂, h₂⟩

/-- **The number match at a numeral IN TAIL POSITION, untyped** (lead107; PROVED by unfolding `evalMatch`): the access
(no `natScrutinee`: untyped), a numeral `w`, the arm it selects run inside `joinDrop` (D84) from the access's end,
handed the match's hint. -/
theorem matchNatInv_tail {n : Nat} {p : Place} {z u : Term} {E : Option Value} {st st' : MState} {b : Nat}
    {v : Value} {T? : Option Value} (hdir : p.Direct)
    (h : Runs (Ochr.evalMatch (n + 1) false p z u E true) st b (v, T?) st') :
    ∃ (stA : MState) (bA : Nat) (w : Value) (b₁ : Nat),
      Runs (do Ochr.accessPath n p; Ochr.accessNeutralHead n p) st bA () stA ∧ ckContent stA.env p = some w ∧
      (w = .zero ∨ ∃ x, w = .succ x) ∧
      Runs (Ochr.joinDrop n (.matchNat p z u)
             (do Ochr.demand stA.wantHere; modify fun s => { s with tailNext := true }
                 Ochr.eval n false (if w matches .zero then z else u) E))
        stA b₁ (v, T?) st' := by
  unfold Ochr.evalMatch at h
  obtain ⟨o, s₁, b₁, hp, h₁⟩ := Runs.bind_inv h
  clear h
  obtain ⟨rfl, hs₁⟩ := runs_projIn_direct hdir hp
  subst hs₁
  simp only [Bool.false_eq_true, if_false] at h₁
  obtain ⟨⟨⟩, stA, bA, hacc, h₂⟩ := Runs.bind_assoc_inv h₁
  clear h₁
  obtain ⟨w, s₃, b₃, hmc, h₃⟩ := Runs.bind_inv h₂
  clear h₂
  obtain ⟨rfl, hw⟩ := runs_matchContent_inv hmc
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h₃
  split at h₃
  · obtain ⟨w', s₄, b₄, hw', h₄⟩ := Runs.bind_inv h₃
    obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw'
    subst hw1 hw2
    exact ⟨_, _, .zero, b₄, hacc, hw, .inl rfl, h₄⟩
  · obtain ⟨w', s₄, b₄, hw', h₄⟩ := Runs.bind_inv h₃
    obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw'
    subst hw1 hw2
    exact ⟨_, _, _, b₄, hacc, hw, .inr ⟨_, rfl⟩, h₄⟩
  all_goals first
    | exact (runs_err_false h₃).elim
    | (obtain ⟨_, _, _, -, h₄⟩ := Runs.bind_inv h₃; exact (runs_err_false h₄).elim)
    | (unfold Ochr.stuckOn at h₃; obtain ⟨L, left, log, h₃⟩ := h₃; cases h₃)

/-- **The same inversion with the selected arm a VARIABLE** (lead108; PROVED from `matchNatInv_tail`): the arm `a` the
numeral selects, with the content that selected it (`Z` and `z`, or `S` and `u`), so that no later step reduces the `if`
on the numeral (lead107's composition timed out at `whnf` with that `if` generalised under the arm's run). -/
theorem matchNatInv_tailArm {n : Nat} {p : Place} {z u : Term} {E : Option Value} {st st' : MState} {b : Nat}
    {v : Value} {T? : Option Value} (hdir : p.Direct)
    (h : Runs (Ochr.evalMatch (n + 1) false p z u E true) st b (v, T?) st') :
    ∃ (stA : MState) (bA : Nat) (a : Term) (b₁ : Nat),
      Runs (do Ochr.accessPath n p; Ochr.accessNeutralHead n p) st bA () stA ∧
      ((ckContent stA.env p = some .zero ∧ a = z) ∨ ((∃ x, ckContent stA.env p = some (.succ x)) ∧ a = u)) ∧
      Runs (Ochr.joinDrop n (.matchNat p z u)
             (do Ochr.demand stA.wantHere; modify fun s => { s with tailNext := true }
                 Ochr.eval n false a E))
        stA b₁ (v, T?) st' := by
  obtain ⟨stA, bA, w, b₁, hacc, hw, hw01, hrun⟩ := matchNatInv_tail hdir h
  rcases hw01 with rfl | ⟨x, rfl⟩
  · exact ⟨stA, bA, z, b₁, hacc, .inl ⟨hw, rfl⟩, hrun⟩
  · exact ⟨stA, bA, u, b₁, hacc, .inr ⟨⟨x, hw⟩, rfl⟩, hrun⟩

end Ochr.Meaning.Steps.Machine

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- **`joinDrop`, inverted** (PROVED; restored from 53d75f3c4): the static join from the entry (keeping it), the arm from
the same state, then the checker's own lines after the arm (`joinAfter`: nothing at an empty list, else the drops with the
value waiting, the popped value returned). -/
theorem runs_joinDrop_inv {j : Nat} {mt : Term} {run : M (Value × Option Value)} {st st' : MState} {b : Nat}
    {v : Value} {T? : Option Value} (h : Runs (Ochr.joinDrop (j + 1) mt run) st b (v, T?) st') :
    ∃ (drops net : List Place) (bJ : Nat) (v₀ : Value) (T₀ : Option Value) (st₁ : MState) (b₁ : Nat),
      Runs (Ochr.staticJoin j mt) st bJ (drops, net) st ∧ Runs run st b₁ (v₀, T₀) st₁ ∧
      ∃ b₂, Runs (joinAfter j drops v₀ T₀) st₁ b₂ (v, T?) st' := by
  unfold Ochr.joinDrop at h
  obtain ⟨⟨drops, net⟩, s₁, bJ, hsj, h₁⟩ := Runs.bind_inv h
  clear h
  have hs₁ := Machine.runs_staticJoin_keep hsj
  subst hs₁
  obtain ⟨⟨v₀, T₀⟩, st₁, b₁, hrun, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  simp only at h₂
  exact ⟨drops, net, b, v₀, T₀, st₁, bJ, hsj, hrun, b₁, h₂⟩

/-- The join's lines after the arm only grow the tables (restored from 53d75f3c4). -/
theorem grows_joinAfter (j : Nat) (drops : List Place) (v : Value) (T : Option Value) :
    GrowsM (joinAfter j drops v T) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold joinAfter joinTail
    split
    · exact Machine.growsIn_pure _
    · refine Machine.growsIn_bind Machine.growsIn_getFlags fun fl => ?_
      refine Machine.growsIn_bind (Machine.growsIn_pushTemp _ _ _) fun _ => ?_
      refine Machine.growsIn_bind (Machine.growsIn_forIn_list drops _ fun q _ => ?_) fun _ => ?_
      · exact Machine.growsIn_bind ((Machine.machineGrows j).movedPlace q) fun q' =>
          Machine.growsIn_bind ((Machine.machineGrows j).dropAtJoin q') fun _ => Machine.growsIn_pure _
      · exact Machine.growsIn_bind Machine.growsIn_popTemp fun _ =>
          Machine.growsIn_bind (Machine.growsIn_setFlags fl) fun _ => Machine.growsIn_pure _

/-- **The reference's tail match at several constructors fails where its arm does** (PROVED by unfolding, as
`runT_matchSev_val`). -/
theorem runT_matchTail_none {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {p : Place} {ty : String}
    {arms : List (Hint × Term)} {s sA : SState} {tg : Sem} {c : Nat}
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false)) (hT : TagOk K φ p s)
    (htag : tagOf K φ p indTag s = some (tg, sA)) (hnp : tg ≠ .proof) (hc : tg.asNat = some c)
    (harm : runArm K ρ φ true H c arms sA = none) :
    runT K ρ φ true H (.matchInd p ty arms) s = none := by
  rw [runT]
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind, Bool.true_eq_false, false_and, ↓reduceIte]
  cases tg <;> first
    | exact absurd rfl hnp
    | simp only [hc, tailHint_true, harm]

/-- **The reference's tail match at several constructors passes its join's strict test where it runs** (lead145,
PROVED by unfolding, as `runT_matchSev_val`): the join's `optCheck` fails the run otherwise. -/
theorem jok_of_runT_matchSev {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {p : Place} {ty : String}
    {arms : List (Hint × Term)} {s sA s₁ : SState} {tg : Sem} {c : Nat} {r : Res} (hone : oneCtor K.Γ ty = false)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false)) (hT : TagOk K φ p s)
    (htag : tagOf K φ p indTag s = some (tg, sA)) (hnp : tg ≠ .proof) (hc : tg.asNat = some c)
    (harm : runArm K ρ φ true H c arms sA = some (r, s₁))
    (h : (runT K ρ φ true H (.matchInd p ty arms) s).isSome) :
    JoinDropOk K φ (movedPlaces φ sA) (.matchInd p ty arms) s₁ := by
  refine Classical.byContradiction fun hj => ?_
  have hip : tg.isProof = false := by cases tg <;> first | exact absurd rfl hnp | rfl
  have hjo : optCheck (tg.isProof = true ∨ oneCtor K.Γ ty = true ∨
      JoinDropOk K φ (movedPlaces φ sA) (.matchInd p ty arms) s₁) = none := by
    unfold optCheck; rw [if_neg]; simp only [hip, hone, Bool.false_eq_true, false_or]; exact hj
  rw [runT] at h
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false] at h
  rw [SM.guarded_of hT, htag] at h
  simp only [bind, Option.bind, Bool.true_eq_false, false_and, ↓reduceIte] at h
  cases tg <;> first
    | exact absurd rfl hnp
    | (simp only [hc, tailHint_true, harm, Option.bind_some] at h; rw [hjo] at h; simp at h)

section
variable {K : RunCtx} {φ : Future}

/-- **The match on several constructors in tail position, on a constructor value, `CoreSimK`** (DERIVED): ASSUMES
`MatchIndTagG`, `JoinDropG` (MIXED) with `TypedKeptG`, `ValsCongrA`, `MachineClean`, `Strict.FundCtx K`; the inversions
(`Machine.matchValInv_sevTail`, `runs_joinDrop_inv`) and the reference's clause (`runT_matchSev_val`) PROVED. The tail
class of the deleted `sevVal_coreK` (53d75f3c4), adapted: no entry, no scrutinee's type (untyped), the access clause
from the inversion. -/
theorem matchTailSev_coreK (hTag : MatchIndTagG) (hJD : JoinDropG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hcl : MachineClean) (hc : Strict.FundCtx K) {ρ : Assignment} {n : Nat} {p : Place} {ty : String}
    {arms : List (Hint × Term)} (ih : IH K φ n) (hdir : p.Direct) (hone : oneCtor K.Γ ty = false) :
    CoreSimK K ρ φ n (.matchInd p ty arms)
      (fun st => 0 < st.env.size ∧ st.curTail = true ∧ NotByType st (.matchInd p ty arms)) := by
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, htl, hNB⟩ := hP
  -- in tail position the run is not type-checking (`CoreSimK`'s own premise)
  obtain rfl : typed = false := by
    cases typed with
    | false => rfl
    | true => rw [hctl rfl] at htl; cases htl
  have hnb := hNB st (Kern.rfl' st)
  -- the fuel: `evalCore (m+1)`, `evalMatchInd (k+1)`, `joinDrop (j+1)`, the arm at `j+1`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => unfold Ochr.evalCore at h; simp only [Machine.runs_exhausted_iff] at h
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨b₀, h₀⟩ := Machine.runs_evalCore_matchInd hnb h
  clear h
  rw [htl] at h₀
  simp only [Bool.false_eq_true, if_false] at h₀
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    cases m with
    | zero => unfold Ochr.evalMatchInd at h₀; simp only [Machine.runs_exhausted_iff] at h₀
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨d, stA, bA, c, hh, ps, fs, h', a, b₁, hfind, hsort, hacc, hcon, -, hget, hrun⟩ :=
    Machine.matchValInv_sevTail hdir hnb h₀
  clear h₀
  have hlen : d.ctors.length ≠ 1 := by
    have h1 := find_of_prefix' hp.ctx.inds hfind
    simp only [oneCtor, h1] at hone
    intro e; rw [e] at hone; simp at hone
  replace hrun := hrun hlen
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => unfold Ochr.joinDrop at hrun; simp only [Machine.runs_exhausted_iff] at hrun
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨drops, net, bSJ, v₀, T₀, st₁, b₂, hsj, harm, b₃, hja⟩ := runs_joinDrop_inv hrun
  clear hrun
  -- the join's drops (any list): the tables grow along them, so the table is aligned at the arm's exit
  have hD₁ : DecTab K.D st₁ := DecTab.back hD (Runs.grows (grows_joinAfter j drops v₀ T₀) hja)
  unfold Ochr.demand at harm
  rw [Machine.runs_modify_bind, Machine.runs_modify_bind] at harm
  -- the tables, from the end back
  have hk₀ : Kern stA { stA with wantTy := stA.wantHere, tailNext := true } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hme₀ : ModeEq stA { stA with wantTy := stA.wantHere, tailNext := true } := ⟨rfl, rfl, rfl, rfl⟩
  have hD₀ : DecTab K.D { stA with wantTy := stA.wantHere, tailNext := true } :=
    DecTab.back hD₁ (Runs.grows (grows_eval _ _ _ _) harm)
  have hDA : DecTab K.D stA := DecTab.of_kern hk₀.symm hD₀
  -- the tag
  obtain ⟨hTok, tg, sA, ρA, ΔA, πA, htag, heA, hKA, htnA, htdA, hgA, hpA, hrA, hTA, hnp, cT, hcT, hcTlt, hcTk⟩ :=
    hTag K ρ φ π st stA s p ty d (j + 1) bA (fun m' hm' => ih m' (by omega)) hm hne hp hr hS hDA hfind hsort hacc
      (.inl ⟨_, _, _, _, hcon⟩) -- lead138 (row 40): the dispatch found a constructor value of `ty`
  obtain rfl : c = cT := hcTk c hh ps fs hcon
  have hSA : Strict.SGood K.dm K.Γ φ sA := Strict.sgood_tagOf hS hTok htag
  have hetA := hTK.2.2.2.1 (j + 1) p ty K ρ π st stA bA () ρA ΔA πA _ none none hp hacc heA hpA het
  have hclA : StClean stA := (indAccess_clean hcl hec.clean hacc).clean
  have hK₀ : Kept st { stA with wantTy := stA.wantHere, tailNext := true } := hKA.trans (Kept.of_kern hk₀ hme₀)
  have habS : st.absTy.size ≤ stA.absTy.size := heA.abs
  have hagree : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔA ρ ρA σ := fun σ hσ => by
    obtain ⟨a', d'⟩ := heA.agree σ (hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ))
    exact ⟨a'.symm, d'.symm⟩
  have hvA : a.valsOk (Strict.ValsE K ρ φ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hv)
  have hecA : a.valsOk (EmbOk K.Γ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hec.vals)
  have hnhA : a.hasHolePrim = false := arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh)
  have habA : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  have hetArm : a.EmbTyped { K with Δ := ΔA } ρA stA :=
    hetA.sub (fun σ hσ => by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  -- the arm's hint is the match's own (untyped, at tail: `evalMatchInd`'s `E`), the reference's at `tailHint true`
  have hhA : hintM { K with Δ := ΔA } ρA hint = hintM K ρ hint := hintM_congrA hhb heA.agree
  have hokA : false = false → (runT { K with Δ := ΔA } ρA φ true (hintM { K with Δ := ΔA } ρA hint) a sA).isSome :=
    fun e => by
      have h1 := hok e
      rw [htl] at h1
      rw [hhA, ← runT_congrA K ΔA ρ ρA φ _ a _ _ hagree, ← runArm_get arms c h' a hget]
      rcases hra : runArm K ρ φ true (hintM K ρ hint) c arms sA with _ | ⟨r, s₁⟩
      · rw [runT_matchTail_none hfl hTok htag hnp hcT hra] at h1; cases h1
      · rfl
  -- the arm, by the induction hypothesis
  have hO := (ih (j + 1) (by omega) ΔA ρA).1 K.uc a { stA with wantTy := stA.wantHere, tailNext := true } st₁
    false hint v₀ T₀ sA πA
    (hue.mono (Nat.le_of_eq hK₀.size.symm)) (hm.of_kept hK₀) (fun e => by cases e) (by rw [hK₀.size]; exact hne)
    (.inl (show stA.tailDecl = none by rw [htdA, htd]))
    (hpA.of_kern hk₀) (hrt.move hK₀.stack habS fun σ hσ => (heA.agree σ hσ).1) (hrA.of_kern hk₀) hSA
    (hVC K ΔA ρ ρA φ a hagree hvA) (absBelow_mono habA habS)
    (Term.EmbTyped.of_absTy (st := stA) (st₀ := { stA with wantTy := stA.wantHere, tailNext := true }) rfl hetArm)
    (hcho.of_imp (fun _ h => Ochr.Term.arms_get_headOnlyN hget (by simpa [Ochr.Term.headOnlyN] using h))) (hhb.mono habS) ⟨hclA.of_kern hk₀, hecA, hec.hintC.mono habS⟩ hnhA hokA hD₁ none (optTyClean_none _) b₂ harm
  obtain ⟨⟨ρ₂, Δ₂, π₂, r, s₁, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ := outGK_of_outLK hO
  have hx' : runT K ρ φ true (hintM K ρ hint) a sA = some (r, s₁) := by
    rw [← hhA, runT_congrA K ΔA ρ ρA φ _ a _ _ hagree]; exact hx₂
  obtain ⟨hgR, -, -, hS₁⟩ := Strict.fund_all hc a (valsP_of_E hvA) true _ _ s₁ r hSA hx'
  -- the join (its drops, the POPPED value returned), by `JoinDropG` (the popped value's meaning from the clause)
  obtain ⟨hTT, hk₃, hjok, ρ₃, Δ₃, π₃, he₃, hK₃, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃, hT₃⟩ :=
    hJD.val (K := { K with Δ := Δ₂ }) (ρ := ρ₂) (φ := φ) (π := π₂) (sE := sA) (s₁ := s₁) hsj ⟨ρA, ΔA, πA, hpA, hrA⟩ hDA
      ((Kept.of_kern hk₀ hme₀).trans hK₂) hp₂ hr₂ hS₁ hm₂ ha₂ hl₂
      hkind hgR
      (hRet _ false a _ none _ b₂ (v₀, T₀) st₁ (hclA.of_kern hk₀)
        ⟨absBelow_mono habA habS, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hecA, embOk_bbr hecA⟩
        (hec.hintC.mono habS) (optTyClean_none _) harm) hja
      -- lead145: the join's strict end where the run is not type-checking, from the reference's run (`hok`)
      (jok_of_runT_matchSev (K := K) (ρ := ρ) hone hfl hTok htag hnp hcT (by rw [runArm_get arms c h' a hget]; exact hx')
        (by have h1 := hok rfl; rwa [htl] at h1))
      -- lead170 (ruling (3)): the induction hypothesis at the join's fuel
      (ih.lower (by omega) Δ₂)
  subst hTT
  refine ⟨⟨ρ₃, Δ₃, π₃, r, joinDrop K φ (movedPlaces φ sA) (.matchInd p ty arms) s₁,
      (heA.trans (Ext.of_kern_left hk₀ he₂)).trans he₃, ?_, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃.trans (hg₂.trans hgA),
    -- the twelfth change: the access's (per-fact), the arm's, the join's (`JoinDropG`)
    hTA.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans' (hT₂.trans' hT₃))⟩,
    (hK₀.trans hK₂).trans hK₃, hk₃⟩
  rw [htl, runT_matchSev_val hone hfl hTok htag hnp hcT (by rw [runArm_get arms c h' a hget]; exact hx') hjok]

/-- **The step for a match on several constructors IN TAIL POSITION, on a constructor value** (DERIVED; lead107):
`CoreSimK` at `.matchInd p ty arms` (a direct scrutinee, several constructors) in the class: a frame, the tail flag set,
not by type. A run in tail position is never type-checking (`CoreSimK`'s premise `typed = true → curTail = false`), and an
untyped run past the access is at a constructor value or fails, so neither is a premise. ASSUMES 2 named facts,
`MatchIndTagG` and `JoinDropG` (MIXED), with `TypedKeptG`, `ValsCongrA`, `MachineClean`, `Strict.FundCtx K` (as every
derived step). Replaces `MatchTailSevG`'s `.matchInd` half (and is stronger: no premise on the declared reading). -/
theorem stepMatchTailSev_val (hTag : MatchIndTagG) (hJD : JoinDropG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hcl : MachineClean) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = false →
      CoreSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ st.curTail = true ∧ NotByType st (.matchInd p ty arms)) :=
  fun _ ih Δ _ _ _ _ hdir hone =>
    matchTailSev_coreK (K := { K with Δ := Δ }) hTag hJD hTK hVC hcl ⟨hc.globals, hc.sorts⟩ ih hdir hone

end

/-! ## The match on a number in tail position (lead107) -/

/-- **The number's tag at an UNTYPED access** (MIXED, NEW, lead107; unproved; its consumer: `matchTailNat_coreK`, the number's tail step,
lead108): `MatchTagG` (row 29) at the access an
untyped run makes, which skips `natScrutinee` (`evalMatch`: `if typed then natScrutinee`), and with the access's
typedness clause (`TypedKeptG` keeps typedness at the typed access only). The checker's access of `p`
(`accessPath`, `accessNeutralHead`) against the reference's `tagOf` at `natTag`: the relation after, under an extension,
what a run keeps, typedness kept, and the tag against the content (`Z` reads `0`, `S(w)` reads `1`; an untyped run that
finds an unknown or a neutral is stuck, so no clause for them). RESTATED by lead120 (17 December; `OPEN.md` row 222, lead119's attack): the reference's access passing its strict test
(`TagOk K φ p s`) is a HYPOTHESIS, no longer a conclusion: concluded, it was false where the untyped access ends a borrow
whose content is open (no [Repack] in an untyped run; the reference's `EndOk` asks closed membership). The consumer has it
from its untyped entry condition (the reference's run of the match succeeds, so its guarded tag passed:
`tagOk_of_runT_matchNat`). -/
def MatchTagUG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st stA : MState) (s : SState) (p : Place) (m bA : Nat),
    IH K φ m →
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s → DecTab K.D stA →
    Runs (do Ochr.accessPath m p; Ochr.accessNeutralHead m p) st bA () stA → TagOk K φ p s →
    ∃ (tg : Sem) (sA : SState) (ρA : Assignment) (ΔA : Nat → TyS) (πA : Nat → Nat),
      tagOf K φ p natTag s = some (tg, sA) ∧ Ext K ρ π st stA ρA ΔA πA ∧ Kept st stA ∧
      stA.tailNext = st.tailNext ∧ stA.tailDecl = st.tailDecl ∧
      hintM { K with Δ := ΔA } ρA stA.goal = hintM K ρ st.goal ∧
      Pre { K with Δ := ΔA } ρA stA ∧ Rel { K with Δ := ΔA } ρA φ πA stA sA ∧
      TempsMean K ρ φ π st stA ρA ΔA πA ∧
      (∀ t : Term, t.EmbTyped K ρ st → t.EmbTyped { K with Δ := ΔA } ρA stA) ∧
      (ckContent stA.env p = some .zero → tg.asNat = some 0) ∧
      (∀ w, ckContent stA.env p = some (.succ w) → tg.asNat = some 1)

/-- The untyped access keeps cleanliness (from `MachineClean`; as `natAccess_clean`). -/
theorem natAccessU_clean (hcl : MachineClean) {m : Nat} {p : Place} {s s' : MState} {b : Nat} (hs : StClean s)
    (h : Runs (do Ochr.accessPath m p; Ochr.accessNeutralHead m p) s b () s') : OnAnchorC s s' :=
  ((cleanIn_bind (hcl.accessPath m p s) fun _ s₂ _ _ => hcl.accessNeutralHead m p s₂).run hs h).1

/-- **The reference's tail match on a number fails where its arm does** (PROVED by unfolding, as
`runT_matchNat_tailData`). -/
theorem runT_matchNatTail_none {K : RunCtx} {ρ : Assignment} {φ : Future} (hint : TyS) (p : Place) (z u : Term)
    {s sA : SState} {tg : Sem} {c : Nat}
    (hfl : K.D.flags (scopeOf s) (.matchNat p z u) = (false, false))
    (hT : TagOk K φ p s) (htag : tagOf K φ p natTag s = some (tg, sA)) (hc : tg.asNat = some c)
    (harm : runT K ρ φ true hint (if c = 0 then z else u) sA = none) :
    runT K ρ φ true hint (.matchNat p z u) s = none := by
  rw [runT]
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind, Bool.true_eq_false, false_and, and_false, ↓reduceIte, hc, tailHint_true]
  rcases c with _ | c
  · simp only [if_true] at harm
    simp only [harm]
  · simp only [Nat.add_one_ne_zero, if_false] at harm
    simp only [harm]

/-- **The reference's tail match on a number, at the selected arm a VARIABLE** (lead108; PROVED from
`runT_matchNatTail_none`, `runT_matchNat_tailData`): with the tag reading `0` and the arm `z`, or `1` and `u`, the match
fails where `a` does and otherwise returns `a`'s result with the join's drop. The two cases are discharged here, so the
composition never meets the `if` on the numeral. -/
theorem runT_matchNatTail_arm {K : RunCtx} {ρ : Assignment} {φ : Future} (hint : TyS) (p : Place) (z u : Term)
    {s sA : SState} {tg : Sem} {c : Nat} {a : Term}
    (hfl : K.D.flags (scopeOf s) (.matchNat p z u) = (false, false))
    (hT : TagOk K φ p s) (htag : tagOf K φ p natTag s = some (tg, sA)) (hc : tg.asNat = some c)
    (hca : (c = 0 ∧ a = z) ∨ (c = 1 ∧ a = u)) :
    (runT K ρ φ true hint a sA = none → runT K ρ φ true hint (.matchNat p z u) s = none) ∧
    (∀ r s₁, runT K ρ φ true hint a sA = some (r, s₁) →
      JoinDropOk K φ (movedPlaces φ sA) (.matchNat p z u) s₁ →
      runT K ρ φ true hint (.matchNat p z u) s = some (r, joinDrop K φ (movedPlaces φ sA) (.matchNat p z u) s₁)) := by
  have hsel : (if c = 0 then z else u) = a := by
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact if_pos rfl
    · exact if_neg Nat.one_ne_zero
  refine ⟨fun h => runT_matchNatTail_none hint p z u hfl hT htag hc (by rw [hsel]; exact h),
    fun r s₁ h hj => runT_matchNat_tailData hint p z u hfl hT htag hc (by rw [hsel]; exact h) hj⟩

/-- **The reference's tail match on a number passes its join's strict test where it runs** (lead145, PROVED by
unfolding, as `runT_matchNat_tailData`). -/
theorem jok_of_runT_matchNatTail {K : RunCtx} {ρ : Assignment} {φ : Future} (hint : TyS) (p : Place) (z u : Term)
    {s sA s₁ : SState} {tg : Sem} {c : Nat} {a : Term} {r : Res}
    (hfl : K.D.flags (scopeOf s) (.matchNat p z u) = (false, false))
    (hT : TagOk K φ p s) (htag : tagOf K φ p natTag s = some (tg, sA)) (hc : tg.asNat = some c)
    (hca : (c = 0 ∧ a = z) ∨ (c = 1 ∧ a = u)) (harm : runT K ρ φ true hint a sA = some (r, s₁))
    (h : (runT K ρ φ true hint (.matchNat p z u) s).isSome) :
    JoinDropOk K φ (movedPlaces φ sA) (.matchNat p z u) s₁ := by
  refine Classical.byContradiction fun hj => ?_
  have hsel : (if c = 0 then z else u) = a := by
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact if_pos rfl
    · exact if_neg Nat.one_ne_zero
  rw [← hsel] at harm
  have hjo : optCheck (JoinDropOk K φ (movedPlaces φ sA) (.matchNat p z u) s₁) = none := by
    unfold optCheck; exact if_neg hj
  rw [runT] at h
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false] at h
  rw [SM.guarded_of hT, htag] at h
  simp only [bind, Option.bind, Bool.true_eq_false, false_and, and_false, ↓reduceIte, hc, tailHint_true] at h
  rcases c with _ | c
  · simp only [if_true] at harm
    simp only [harm] at h; rw [hjo] at h; simp at h
  · simp only [Nat.add_one_ne_zero, if_false] at harm
    simp only [harm] at h; rw [hjo] at h; simp at h

section
variable {K : RunCtx} {φ : Future}

/-- **The reference's match on a number passes its access's strict test where it runs** (lead120, PROVED by unfolding):
its tag is guarded by `TagOk` (`SM.guarded`), so a run that succeeds passed it. -/
theorem tagOk_of_runT_matchNat {K : RunCtx} {ρ : Assignment} {φ : Future} (tl : Bool) (hint : TyS) (p : Place)
    (z u : Term) {s : SState} (hfl : K.D.flags (scopeOf s) (.matchNat p z u) = (false, false))
    (h : (runT K ρ φ tl hint (.matchNat p z u) s).isSome) : TagOk K φ p s := by
  refine Classical.byContradiction fun hT => ?_
  rw [runT] at h
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false] at h
  simp [SM.guarded, hT, bind, Option.bind] at h

/-- **The match on a number in tail position, `CoreSimK`** (DERIVED; lead108): ASSUMES `MatchTagUG`, `JoinDropG` (MIXED)
with `ValsCongrA`, `MachineClean`, `Strict.FundCtx K`; the inversion (`Machine.matchNatInv_tailArm`, the arm a variable),
`runs_joinDrop_inv` and the reference's clause at the arm (`runT_matchNatTail_arm`) PROVED. `matchTailSev_coreK`'s route
at `.matchNat`: the arm is named by the inversion, so no step reduces the `if` on the numeral (lead107's timeout). -/
theorem matchTailNat_coreK (hTagU : MatchTagUG) (hJD : JoinDropG) (hVC : ValsCongrA)
    (hcl : MachineClean) (hc : Strict.FundCtx K) {ρ : Assignment} {n : Nat} {p : Place} {z u : Term}
    (ih : IH K φ n) (hdir : p.Direct) :
    CoreSimK K ρ φ n (.matchNat p z u) (fun st => 0 < st.env.size ∧ st.curTail = true) := by
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, htl⟩ := hP
  -- in tail position the run is not type-checking (`CoreSimK`'s own premise)
  obtain rfl : typed = false := by
    cases typed with
    | false => rfl
    | true => rw [hctl rfl] at htl; cases htl
  -- the fuel: `evalCore (m+1)`, `evalMatch (k+1)`, `joinDrop (j+1)`, the arm at `j+1`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => unfold Ochr.evalCore at h; simp only [Machine.runs_exhausted_iff] at h
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨b₀, h₀⟩ := Machine.runs_evalCore_matchNat h
  clear h
  rw [htl] at h₀
  simp only [Bool.false_eq_true, if_false] at h₀
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    cases m with
    | zero => unfold Ochr.evalMatch at h₀; simp only [Machine.runs_exhausted_iff] at h₀
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨stA, bA, a, b₁, hacc, hsel, hrun⟩ := Machine.matchNatInv_tailArm hdir h₀
  clear h₀
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => unfold Ochr.joinDrop at hrun; simp only [Machine.runs_exhausted_iff] at hrun
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨drops, net, bSJ, v₀, T₀, st₁, b₂, hsj, harm, b₃, hja⟩ := runs_joinDrop_inv hrun
  clear hrun
  have hD₁ : DecTab K.D st₁ := DecTab.back hD (Runs.grows (grows_joinAfter j drops v₀ T₀) hja)
  unfold Ochr.demand at harm
  rw [Machine.runs_modify_bind, Machine.runs_modify_bind] at harm
  have hk₀ : Kern stA { stA with wantTy := stA.wantHere, tailNext := true } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hme₀ : ModeEq stA { stA with wantTy := stA.wantHere, tailNext := true } := ⟨rfl, rfl, rfl, rfl⟩
  have hD₀ : DecTab K.D { stA with wantTy := stA.wantHere, tailNext := true } :=
    DecTab.back hD₁ (Runs.grows (grows_eval _ _ _ _) harm)
  have hDA : DecTab K.D stA := DecTab.of_kern hk₀.symm hD₀
  -- the tag (the untyped access's), and the numeral it reads selecting the arm
  -- lead120 (row 222): the reference's access passes its strict test, from the untyped entry (its run succeeds)
  have hTok : TagOk K φ p s := tagOk_of_runT_matchNat _ _ p z u hfl (hok rfl)
  obtain ⟨tg, sA, ρA, ΔA, πA, htag, heA, hKA, htnA, htdA, hgA, hpA, hrA, hTA, hetT, hz, hs⟩ :=
    hTagU K ρ φ π st stA s p (j + 1) bA (fun m' hm' => ih m' (by omega)) hm hne hp hr hS hDA hacc hTok
  obtain ⟨c, hcT, hca⟩ : ∃ c, tg.asNat = some c ∧ ((c = 0 ∧ a = z) ∨ (c = 1 ∧ a = u)) := by
    rcases hsel with ⟨hw, ha⟩ | ⟨⟨x, hw⟩, ha⟩
    · exact ⟨0, hz hw, .inl ⟨rfl, ha⟩⟩
    · exact ⟨1, hs x hw, .inr ⟨rfl, ha⟩⟩
  have hsub : a = z ∨ a = u := hca.imp (·.2) (·.2)
  obtain ⟨hrefN, hrefS⟩ := runT_matchNatTail_arm (ρ := ρ) (hintM K ρ hint) p z u hfl hTok htag hcT hca
  -- the arm's facts, from the match's (the arm is `z` or `u`)
  have hatom : ∀ f, a.anyAtom f = true → (Term.matchNat p z u).anyAtom f = true := fun f hf => by
    rcases hsub with rfl | rfl <;> simp [Term.anyAtom, hf]
  have hSA : Strict.SGood K.dm K.Γ φ sA := Strict.sgood_tagOf hS hTok htag
  have hetA := hetT _ het
  have hclA : StClean stA := (natAccessU_clean hcl hec.clean hacc).clean
  have hK₀ : Kept st { stA with wantTy := stA.wantHere, tailNext := true } := hKA.trans (Kept.of_kern hk₀ hme₀)
  have habS : st.absTy.size ≤ stA.absTy.size := heA.abs
  have hagree : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔA ρ ρA σ := fun σ hσ => by
    obtain ⟨a', d'⟩ := heA.agree σ (hab σ (hatom _ hσ))
    exact ⟨a'.symm, d'.symm⟩
  have hvA : a.valsOk (Strict.ValsE K ρ φ) := by rcases hsub with rfl | rfl; exact hv.1; exact hv.2
  have hecA : a.valsOk (EmbOk K.Γ) := by rcases hsub with rfl | rfl; exact hec.vals.1; exact hec.vals.2
  have hnhA : a.hasHolePrim = false := by
    simp only [Term.hasHolePrim, Bool.or_eq_false_iff] at hnh
    rcases hsub with rfl | rfl; exact hnh.1; exact hnh.2
  have habA : a.absBelow st.absTy.size := fun σ hσ => hab σ (hatom _ hσ)
  have hetArm : a.EmbTyped { K with Δ := ΔA } ρA stA := hetA.sub (fun σ hσ => hatom _ hσ)
  -- the arm's hint is the match's own (untyped, at tail: `evalMatch`'s `E`), the reference's at `tailHint true`
  have hhA : hintM { K with Δ := ΔA } ρA hint = hintM K ρ hint := hintM_congrA hhb heA.agree
  have hokA : false = false → (runT { K with Δ := ΔA } ρA φ true (hintM { K with Δ := ΔA } ρA hint) a sA).isSome :=
    fun e => by
      have h1 := hok e
      rw [htl] at h1
      rw [hhA, ← runT_congrA K ΔA ρ ρA φ _ a _ _ hagree]
      rcases hra : runT K ρ φ true (hintM K ρ hint) a sA with _ | ⟨r, s₁⟩
      · rw [hrefN hra] at h1; cases h1
      · rfl
  -- the arm, by the induction hypothesis
  have hO := (ih (j + 1) (by omega) ΔA ρA).1 K.uc a { stA with wantTy := stA.wantHere, tailNext := true } st₁
    false hint v₀ T₀ sA πA
    (hue.mono (Nat.le_of_eq hK₀.size.symm)) (hm.of_kept hK₀) (fun e => by cases e) (by rw [hK₀.size]; exact hne)
    (.inl (show stA.tailDecl = none by rw [htdA, htd]))
    (hpA.of_kern hk₀) (hrt.move hK₀.stack habS fun σ hσ => (heA.agree σ hσ).1) (hrA.of_kern hk₀) hSA
    (hVC K ΔA ρ ρA φ a hagree hvA) (absBelow_mono habA habS)
    (Term.EmbTyped.of_absTy (st := stA) (st₀ := { stA with wantTy := stA.wantHere, tailNext := true }) rfl hetArm)
    (hcho.of_imp (fun _ h => by simp only [Ochr.Term.headOnlyN, Bool.and_eq_true] at h; rcases hsub with rfl | rfl; exact h.1; exact h.2)) (hhb.mono habS) ⟨hclA.of_kern hk₀, hecA, hec.hintC.mono habS⟩ hnhA hokA hD₁ none (optTyClean_none _) b₂ harm
  obtain ⟨⟨ρ₂, Δ₂, π₂, r, s₁, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ := outGK_of_outLK hO
  have hx' : runT K ρ φ true (hintM K ρ hint) a sA = some (r, s₁) := by
    rw [← hhA, runT_congrA K ΔA ρ ρA φ _ a _ _ hagree]; exact hx₂
  obtain ⟨hgR, -, -, hS₁⟩ := Strict.fund_all hc a (valsP_of_E hvA) true _ _ s₁ r hSA hx'
  -- the join (its drops, the POPPED value returned), by `JoinDropG` (the popped value's meaning from the clause)
  obtain ⟨hTT, hk₃, hjok, ρ₃, Δ₃, π₃, he₃, hK₃, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃, hT₃⟩ :=
    hJD.val (K := { K with Δ := Δ₂ }) (ρ := ρ₂) (φ := φ) (π := π₂) (sE := sA) (s₁ := s₁) hsj ⟨ρA, ΔA, πA, hpA, hrA⟩ hDA
      ((Kept.of_kern hk₀ hme₀).trans hK₂) hp₂ hr₂ hS₁ hm₂ ha₂ hl₂
      hkind hgR
      (hRet _ false a _ none _ b₂ (v₀, T₀) st₁ (hclA.of_kern hk₀)
        ⟨absBelow_mono habA habS, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hecA, embOk_bbr hecA⟩
        (hec.hintC.mono habS) (optTyClean_none _) harm) hja
      -- lead145: the join's strict end where the run is not type-checking, from the reference's run (`hok`)
      (jok_of_runT_matchNatTail (K := K) (ρ := ρ) (hintM K ρ hint) p z u hfl hTok htag hcT hca hx'
        (by have h1 := hok rfl; rwa [htl] at h1))
      -- lead170 (ruling (3)): the induction hypothesis at the join's fuel
      (ih.lower (by omega) Δ₂)
  subst hTT
  refine ⟨⟨ρ₃, Δ₃, π₃, r, joinDrop K φ (movedPlaces φ sA) (.matchNat p z u) s₁,
      (heA.trans (Ext.of_kern_left hk₀ he₂)).trans he₃, ?_, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃.trans (hg₂.trans hgA),
    -- the twelfth change: the access's (per-fact), the arm's, the join's (`JoinDropG`)
    hTA.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans' (hT₂.trans' hT₃))⟩,
    (hK₀.trans hK₂).trans hK₃, hk₃⟩
  rw [htl, hrefS r s₁ hx' hjok]

/-- **The step for a match on a number IN TAIL POSITION** (DERIVED; lead108): `CoreSimK` at `.matchNat p z u` (a direct
scrutinee) in the class: a frame, the tail flag set. A run in tail position is never type-checking (`CoreSimK`'s premise
`typed = true → curTail = false`), and an untyped run past the access is at a numeral or fails, so neither is a premise;
nor is the declared reading. ASSUMES 2 named facts, `MatchTagUG` and `JoinDropG` (MIXED), with `ValsCongrA`,
`MachineClean`, `Strict.FundCtx K` (as every derived step). Replaces `MatchTailNatG` (deleted; this is stronger: no premise
on the declared reading). -/
theorem stepMatchTailNat_val (hTagU : MatchTagUG) (hJD : JoinDropG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (z u : Term), p.Direct →
      CoreSimK { K with Δ := Δ } ρ φ n (.matchNat p z u) (fun st => 0 < st.env.size ∧ st.curTail = true) :=
  fun _ ih Δ _ _ _ _ hdir =>
    matchTailNat_coreK (K := { K with Δ := Δ }) hTagU hJD hVC hcl ⟨hc.globals, hc.sorts⟩ ih hdir

end

end Ochr.Meaning.Steps.Form.Master
