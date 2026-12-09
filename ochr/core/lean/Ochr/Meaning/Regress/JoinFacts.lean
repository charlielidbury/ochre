import Ochr.Meaning.Regress.JoinSites
import Ochr.Meaning.Steps.MatchLend

/-!
# The borrow-typed match's named facts at `W1` (lead75, task 2; docs/31 D388)

`W1 : Nat := (let y = 1; let ry = &y; let k = Z; let r = match k { Z => ry, S m => ry }; clone(*r))`
(`Regress/JoinSites.lean`). The checker's run of the match is cut at the seams of `evalMatch` and `joinEnds`: the
scrutinee's tag, `blockEntry`, the marking (`markReserved`), the arm with the drops (`joinDrop`), the lending
(`lendResult`). Each fragment is run by the kernel from the hand-written state before it, and its result and end state
checked against the hand-written state after it (`sameEnv`, the counter): the states are `JoinSites`' (`sJM`, `sJA`,
`sJX`, `sJE`), each tied there by `#guard` to the state the real checker recorded. At those states each named fact's
hypotheses and conclusion are PROVED (standard axioms), with the reference's states of `JoinSites`' run (`sR0`, `sR2`,
`sR4`).
-/

namespace Ochr.Meaning.Regress.JoinFacts

open Ochr Ochr.Test Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Regress.GenNeutralContent Ochr.Meaning.Regress.JoinSites

/-! ## The checker's fragments, kernel-evaluated -/

/-- The scrutinee's type test and access (`MatchTagG`'s run). -/
abbrev tagRun : M Unit := do Ochr.natScrutinee 98 (.var 0); Ochr.accessPath 98 (.var 0); Ochr.accessNeutralHead 98 (.var 0)

theorem ok_tag : isOk tagRun sJM 100000 = true := by decide +kernel
theorem end_tag : (sameEnv (outSt tagRun sJM 100000).env sJM.env && (outSt tagRun sJM 100000).nextLoan == 1) = true := by
  decide +kernel

/-- The captures `blockEntry` returns: `ry` by move, `k` read. -/
def capsW : Array (Place × Nat) := #[(.var 1, 2), (.var 0, 0)]

def isCapsW : Array (Place × Nat) → Bool
  | #[(.var 1, 2), (.var 0, 0)] => true
  | _ => false

theorem ok_entry : isOk (Ochr.blockEntry 98 tM) sJM 100000 = true := by decide +kernel
theorem val_entry : isCapsW (outVal (Ochr.blockEntry 98 tM) sJM 100000) = true := by decide +kernel
theorem end_entry : (sameEnv (outSt (Ochr.blockEntry 98 tM) sJM 100000).env sJM.env &&
    (outSt (Ochr.blockEntry 98 tM) sJM 100000).nextLoan == 1) = true := by decide +kernel

/-- The marking: label `1` reserved, `y` marked for it (`y = lent₁ loan₀`): the arm's entry `sJA`. -/
theorem ok_mark : isOk (markReserved 97 capsW) sJM 100000 = true := by decide +kernel
theorem val_mark : outVal (markReserved 97 capsW) sJM 100000 = 1 := by decide +kernel
theorem end_mark : (sameEnv (outSt (markReserved 97 capsW) sJM 100000).env sJA.env &&
    (outSt (markReserved 97 capsW) sJM 100000).nextLoan == 2) = true := by decide +kernel

/-- The arm (`ry`, a move) and the join's drops: `ry` moved, the borrow returned, `y` still marked: the arm's exit
`sJX`. -/
abbrev armRun : M (Value × Option Value) :=
  Ochr.joinDrop 97 tM (do Ochr.demand true; modify fun s => { s with tailNext := false }; Ochr.eval 97 true (.place (.var 1)) none)

theorem ok_arm : isOk armRun sJA 100000 = true := by decide +kernel
theorem val_arm : isOut (outVal armRun sJA 100000) = true := by decide +kernel
theorem end_arm : (sameEnv (outSt armRun sJA 100000).env sJX.env && (outSt armRun sJA 100000).nextLoan == 2) = true := by
  decide +kernel

/-- The join's drops as the checker computes them, at the arm's ENTRY `sJA` (`staticJoin_before`): `[ry]`. -/
def dropsA : List Place := [.var 1]

/-- `JoinDropG`'s run (the drops with the result in flight) after the arm, over the ENTRY-time list (RULING-79-SJS):
nothing changes (both arms move `ry`). -/
abbrev dropRun : M Unit := do
  let drops := dropsA
  Ochr.pushTemp vR (some (.tRef .tNat)) "joinDrop"
  for q in drops do Ochr.dropAtJoin 97 (← Ochr.movedPlace 97 q)
  discard Ochr.popTemp

theorem ok_drop : isOk dropRun sJX 100000 = true := by decide +kernel
theorem end_drop : (sameEnv (outSt dropRun sJX 100000).env sJX.env && (outSt dropRun sJX 100000).nextLoan == 2) = true := by
  decide +kernel

/-- The join's drops computed before the arm (at `sJA`: `JoinDropG`'s hypothesis since RULING-79-SJS) and, as a record,
after it (at `sJX`): the same, `[ry]`. (`StaticJoinStableG`, which asked the two to be equal lists everywhere, was
FALSE and is deleted: `Regress/JoinOrder.lean`.) -/
theorem staticJoin_before : isV1 (outVal (Ochr.staticJoin 97 tM) sJA 100000).1 = true := by decide +kernel
theorem staticJoin_after : isV1 (outVal (Ochr.staticJoin 97 tM) sJX 100000).1 = true := by decide +kernel

/-- The lending: `1`'s mark handed to the result's label `0` (`y = lent₀ loan₀`): `sJE`. -/
theorem ok_lend : isOk (lendResult 97 1 capsW vR (some (.tRef .tNat))) sJX 100000 = true := by decide +kernel
theorem val_lend : isOut (outVal (lendResult 97 1 capsW vR (some (.tRef .tNat))) sJX 100000) = true := by decide +kernel
theorem end_lend : (sameEnv (outSt (lendResult 97 1 capsW vR (some (.tRef .tNat))) sJX 100000).env sJE.env &&
    (outSt (lendResult 97 1 capsW vR (some (.tRef .tNat))) sJX 100000).nextLoan == 2) = true := by decide +kernel

/-! ## `Pre` after the join (the conclusion `JoinLendG` owes at `W1`) -/

/-- The kernel after the join. -/
def nE : MState := { env := envJ (.gloan 0 (.loan 0)) .bot #[vR] #[], nextLoan := 2 }

theorem norm_E (T? : Option Value) : (sJE.withTempT vR T?).norm = nE := by
  simp [sJE, sJM, nE, envJ, MState.norm, MState.withTempT, Env.erase, Frame.erase]

theorem values_nE : Env.values nE.env = [.gloan 0 (.loan 0), .bot, .zero, vR] := by
  rw [Env.values, show nE.env = envE #[] from rfl, allPos_envJ1]; rfl

theorem allPos_nE : allPos nE.env = [.bind 0 0, .bind 0 1, .bind 0 2, .temp 0 0] := by
  rw [allPos_eq]; simp [nE, envJ, frameAllPos, List.range_succ]

theorem mem_values_nE {v : Value} (hv : v ∈ Env.values nE.env) :
    v = .gloan 0 (.loan 0) ∨ v = .bot ∨ v = .zero ∨ v = vR := by
  rw [values_nE] at hv; simpa using hv

theorem mem_allPos_nE {p : Pos} (hp : p ∈ allPos nE.env) :
    p = .bind 0 0 ∨ p = .bind 0 1 ∨ p = .bind 0 2 ∨ p = .temp 0 0 := by
  rw [allPos_nE] at hp; simpa using hp

theorem bind_nE {f i : Nat} {b : Binding} (h : nE.env[f]?.bind (fun fr => fr.binds[i]?) = some b) :
    (f = 0 ∧ i = 0 ∧ b = bY (.gloan 0 (.loan 0))) ∨ (f = 0 ∧ i = 1 ∧ b = bRY .bot) ∨ (f = 0 ∧ i = 2 ∧ b = bK) := by
  rcases f with _ | f
  · rcases i with _ | _ | _ | i
    · simp [nE, envJ] at h; exact .inl ⟨rfl, rfl, h.symm⟩
    · simp [nE, envJ] at h; exact .inr (.inl ⟨rfl, rfl, h.symm⟩)
    · simp [nE, envJ] at h; exact .inr (.inr ⟨rfl, rfl, h.symm⟩)
    · simp [nE, envJ] at h
  · simp [nE, envJ] at h

theorem shape_nE (p : Pos) : Env.shape nE.env p = if p = .temp 0 0 then some 0 else none := shape_envE #[] p
theorem live_nE {l : Nat} (h : liveLoan nE.env l = true) : l = 0 := liveLoan_envE (tts := #[]) h
theorem live0_nE : liveLoan nE.env 0 = true := by rw [liveLoan, findBorrow, allPos_nE]; rfl
theorem sites_nE {l : Nat} (hl : l = 0) : Env.sitesOf nE.env l = [⟨.bind 0 0, [], true⟩] := by
  subst hl; exact sitesOf_envE #[]

theorem ckContent_noProof_E {p : Place} (h : ckContent nE.env p = some .proof) : False := by
  unfold ckContent at h
  cases hp : ckVarPos nE.env p.steps.1 with
  | none => rw [hp] at h; cases h
  | some pos =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    have hpos : pos ∈ allPos nE.env := by
      unfold ckVarPos at hp
      split at hp
      · cases hp; rename_i hi
        rw [allPos_nE]
        simp only [show nE.env.size = 1 from rfl, show nE.env[0]!.binds.size = 3 from rfl] at hi ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq, true_and, reduceCtorEq]
        omega
      · cases hp
    have hv : valAt nE.env pos ∈ Env.values nE.env := List.mem_map.mpr ⟨pos, hpos, rfl⟩
    have hb : (valAt nE.env pos).anyAtom (· == .proof) = false := by
      rcases mem_values_nE hv with h' | h' | h' | h' <;> rw [h'] <;> rfl
    have := Form.Master.anyAtom_follow_false (P := (· == .proof)) h hb
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)

/-- **The checker's invariant after the join**, the borrow in flight (a temporary), `ry` moved, `y` lent to the result's
label `0` (its mark handed on, its loan beneath). PROVED. -/
theorem inv_nE (D : Decisions) : Form.Inv D [] nE := by
  have h0 := live0_nE
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ProofBinds.of_B (by first | rfl | (unfold proofBindsB; rw [he]; rfl))⟩, ?_, ?_⟩
  -- (WF1)
  · intro p hp; rcases mem_allPos_nE hp with rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  · intro p _ q _ l h1 h2; rw [shape_nE] at h1 h2
    split at h1 <;> split at h2 <;> simp_all
  -- (WF2)
  · intro v hv l hl
    rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.outerLoans] at hl
    subst hl; exact h0
  · intro l; rw [values_nE]; simp only [List.flatMap_cons, List.flatMap_nil]
    simp [vR, Value.outerLoans]
    exact List.count_le_length
  -- (WF3)
  · exact ⟨fun a => ⟨a, fun b ⟨p, hp, w, hw, hl⟩ => by
      rcases mem_allPos_nE hp with rfl | rfl | rfl | rfl <;> simp [valAt, nE, envJ, bY, bRY, bK, vR] at hw
      obtain ⟨rfl, rfl⟩ := hw; simp [Value.loans] at hl⟩⟩
  -- (WF4)
  · intro v hv; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  -- (WF6)
  · intro σ h
    refine absurd (MState.refd_lt nE 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ h) (Nat.not_lt_zero _)
    · intro v hv σ hσ
      rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b T hb hT σ hσ
      rcases bind_nE hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT <;> subst hT <;>
        simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b P ws j hb hT
      rcases bind_nE hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT
    · intro G hG; simp [nE] at hG
    · intro m σ' h; simp [nE] at h
    · intro σ' v h; simp [nE] at h
    · intro σ' T h; simp [nE] at h
  · intro T hT σ hσ; simp [nE] at hT
  · intro σ r h; simp [nE] at h
  · rfl
  · intro v hv l hl; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.loans] at hl
    rcases hl with rfl | rfl <;> decide
  -- (WF8)
  · intro v hv; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> rfl
  · intro f i b hb T hT; rcases bind_nE hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      simp [bY, bRY, bK] at hT <;> subst hT <;> rfl
  · intro T hT; simp [nE] at hT
  · intro G hG; simp [nE] at hG
  -- (WF10)
  · intro v hv; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> rfl
  -- (WF11)
  · intro f i b hb; rcases bind_nE hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun T hT l => by simp [bY] at hT; subst hT; rfl, fun P ws j h => by simp [bY] at h⟩
    · exact ⟨fun T hT l => by simp [bRY] at hT; subst hT; rfl, fun P ws j h => by simp [bRY] at h⟩
    · exact ⟨fun T hT l => by simp [bK] at hT; subst hT; rfl, fun P ws j h => by simp [bK] at h⟩
  · intro T hT l; simp [nE] at hT
  · intro G hG l; simp [nE] at hG
  · intro m σ h; simp [nE] at h
  · intro σ v h; simp [nE] at h
  -- (WF12)
  · intro k l hk hl x hx hf
    rw [sites_nE (live_nE hk)] at hx
    simp at hx; subst hx; cases hf
    intro _ _ _ _
    exact ⟨⟨.bind 0 0, [], true⟩, by rw [sites_nE (live_nE hl)]; simp, rfl, rfl, rfl⟩
  -- (WF14)
  · intro pos path h l hl x hx hxp
    rw [sites_nE (live_nE hl)] at hx
    simp only [List.mem_singleton] at hx; subst hx
    simp only at hxp; subst hxp
    have := Form.Master.anyAtom_follow_false (P := (· == .bot)) h (v := .gloan 0 (.loan 0)) rfl
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)
  -- (WF15), (WF16)
  · intro v hv l; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> rfl
  · intro v hv; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> rfl
  -- `ShapeFacts`
  · intro p v n args _ _ h; simp at h
  · intro v hv l hl
    rcases mem_values_nE hv with rfl | rfl | rfl | rfl
    · have hl0 : (0 == l) = true := by
        simp only [LoanLive, Value.hasLoanM, Value.anyAtom, Bool.or_false] at hl
        rcases Bool.or_eq_true_iff.mp hl with h | h
        · cases h
        · exact h
      rw [beq_iff_eq] at hl0; subst hl0; exact h0
    · cases hl
    · cases hl
    · simp only [LoanLive, vR, Value.hasLoanM, Value.anyAtom, Bool.or_false, Bool.or_eq_true] at hl
      rcases hl with hl | hl | hl <;> cases hl
  · intro v hv; rcases mem_values_nE hv with rfl | rfl | rfl | rfl <;> rfl
  · intro p _ h; exact (ckContent_noProof_E h).elim
  · intro σ r h; simp [nE] at h
  · intro σ r h; simp [nE] at h
  · refine ⟨?_, fun σ l h => ?_⟩
    · first | rfl | simp [nE] | decide
    · simp [nE] at h
  -- the label counter
  · intro l h; rw [occurs_envE (tts := #[]) rfl h]; decide
  -- (K)
  · refine (fun f i b hb => ?_)
    rcases bind_nE hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩

/-- **`Pre` after the join**, the borrow in flight. PROVED. -/
theorem pre_E (K : RunCtx) (ρ : Assignment) (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) (T? : Option Value) :
    Form.Pre K ρ (sJE.withTempT vR T?) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_E]
  · exact {
      inds := List.nil_prefix
      covers := fun d h => by rw [hΓ] at h; exact absurd h List.not_mem_nil
      faithful := fun _ h => absurd h List.not_mem_nil
      noRefField := fun _ h => absurd h List.not_mem_nil
      noLabel := hnl
      globals := {
        ty := fun n g hf => by simp [nE] at hf
        const := fun n g hf => by simp [nE] at hf
        fn := fun n g t hf => by simp [nE] at hf
        mem := fun n g hf => by simp [nE] at hf
        fixEq := fun n _ _ _ _ _ _ _ hf => by simp [nE] at hf
        accepted := fun n _ _ _ _ _ _ _ hf => by simp [nE] at hf
        retKind := fun n _ _ _ _ _ _ _ hf => by simp [nE] at hf
        codeValFree := fun n g t hf => by simp [nE] at hf
        written := fun n g hf => by simp [nE] at hf
        memBelow := fun n g b hf => by simp [nE] at hf } }
  · rw [hΓ]; exact inv_nE K.D
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro σ _ h; simp [nE] at h
    · intro m σ h; simp [nE] at h
    · intro σ v h; simp [nE] at h
    · intro σ r h; simp [nE] at h
    · intro σ _ h; simp [nE] at h
    · intro G h; simp [MState.goalM, nE] at h
    · intro σ _ h; simp [nE] at h

/-! ## The named facts at `W1`: every hypothesis and conclusion at the recorded states -/

/-- The table's captures. -/
abbrev bcW : List Place × List (Place × Nat) := ([.var 1], [(.var 1, 2), (.var 0, 0)])

theorem capsW_toList : capsW.toList = bcW.2 := rfl

theorem kept_JA : Kept sJM sJA := ⟨by constructor <;> rfl, rfl, rfl, rfl⟩
theorem kept_XE : Kept sJX sJE := ⟨by constructor <;> rfl, rfl, rfl, rfl⟩

theorem sites_JA1 : Env.sitesOf sJA.env 1 = [⟨.bind 0 0, [], true⟩] := by
  unfold Env.sitesOf; rw [show sJA.env = envJ (.gloan 1 (.loan 0)) vR #[] #[] from rfl, allPos_envJ0]; rfl

theorem sites_JX1 : Env.sitesOf sJX.env 1 = [⟨.bind 0 0, [], true⟩] := by
  unfold Env.sitesOf
  rw [show allPos sJX.env = [.bind 0 0, .bind 0 1, .bind 0 2] by rw [allPos_eq]; simp [sJX, sJM, frameAllPos, List.range_succ]]
  rfl

theorem notOcc_JA : ¬ sJA.Occurs 1 := fun h => by
  have := occurs_envJ0 (wy := .gloan 1 (.loan 0)) (.inr rfl) (st := sJA) rfl h; cases this

theorem notOcc_JX : ¬ sJX.Occurs 1 := fun h => by
  obtain ⟨v, hv, h⟩ := h
  rw [Env.values, show allPos sJX.env = [.bind 0 0, .bind 0 1, .bind 0 2] by
    rw [allPos_eq]; simp [sJX, sJM, frameAllPos, List.range_succ]] at hv
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  have e1 : (Value.gloan 1 (.loan 0) == Value.loan 1) = false := rfl
  have e2 : (Value.loan 0 == Value.loan 1) = false := by show Value.beq _ _ = false; simp [Value.beq]
  have e3 : (Value.bot == Value.loan 1) = false := rfl
  have e4 : (Value.zero == Value.loan 1) = false := rfl
  rcases hv with rfl | rfl | rfl <;> simp [valAt, sJX, sJM, bY, bRY, bK, Value.anyAtom, e1, e2, e3, e4] at h

theorem snap_W1 : entrySnapshot bcW sR0 = [⟨.bind 0 0, [], true⟩] := entrySnapshot_sR0

theorem marks_JA : MarksAre 1 (entrySnapshot bcW sR0) sJA.env := fun x => by rw [snap_W1, sites_JA1]
theorem marks_JX : MarksAre 1 (entrySnapshot bcW sR0) sJX.env := fun x => by rw [snap_W1, sites_JX1]

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

theorem matchEntry_sR0 (hd : DecJ K.D) : (matchEntry K φ true tM sR0).1 = sR0 := by
  unfold matchEntry; rw [if_pos rfl]; dsimp only
  rw [scope_sR0, movedPlaces_sR0, hd.caps, entryAccess_sR0]

theorem meanV_W1 : meanV K ρ (fun l => φ (id l)) rJ.2 vR = rJ.1 := Sem.succ_el0 0

theorem strAgree_W1 : StrAgree K ρ (.tRef .tNat) rJ.2 := rfl

/-- **`MatchTagG` at `W1`**: from the match's start (`Pre`, `Rel`, `SGood` proved), the tag's run leaves the state
(`end_tag`); the reference's tag is `0` and its state unchanged; every conclusion holds under no extension. -/
theorem matchTag_W1 (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) :
    (0 < sJM.env.size ∧ Pre K ρ sJM ∧ Rel K ρ φ id sJM sR0 ∧ Strict.SGood K.dm K.Γ φ sR0) ∧
    (TagOk K φ (.var 0) sR0 ∧ tagOf K φ (.var 0) natTag sR0 = some (.el0 Nat 0, sR0) ∧ Form.Ext K ρ id sJM sJM ρ K.Δ id ∧
      Kept sJM sJM ∧ (Sem.el0 Nat 0).asNat = some 0) := by
  exact ⟨⟨Nat.zero_lt_one, pre_M K ρ hΓ hnl, rel_M K ρ φ, hΓ ▸ sgood_sR0 K.dm φ⟩,
    ⟨tagOk_sR0, tagOf_sR0, Form.Ext.refl K ρ id sJM, Kept.rfl' sJM, Sem.asNat_el0 0⟩⟩

/-- **`MatchEntryG` at `W1`**: `blockEntry` leaves the state (`end_entry`, the captures `capsW`); the reference's entry
accesses nothing and its strict test holds; `Pre` and the relation to `(matchEntry …).1 = sR0` hold. -/
theorem matchEntry_W1 (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) (hd : DecJ K.D) :
    MatchEntryOk K φ true tM sR0 ∧ Form.Ext K ρ id sJM sJM ρ K.Δ id ∧ Kept sJM sJM ∧ Pre K ρ sJM ∧
      Rel K ρ φ id sJM (matchEntry K φ true tM sR0).1 := by
  rw [matchEntry_sR0 K φ hd]
  exact ⟨entryOk_sR0 hd, Form.Ext.refl K ρ id sJM, Kept.rfl' sJM, pre_M K ρ hΓ hnl, rel_M K ρ φ⟩

/-- **`JoinMarkG` at `W1`**: hypotheses at the entry (`sJM`, related to `sR0`); the marking returns `1` and leaves `sJA`
(`val_mark`, `end_mark`); conclusion: `Pre` and the relation to the SAME `sR0` at `sJA`, kept, `1` reserved, its marks
the snapshot. -/
theorem joinMark_W1 (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) :
    (0 < sJM.env.size ∧ Pre K ρ sJM ∧ Rel K ρ φ id sJM sR0 ∧ Strict.SGood K.dm K.Γ φ sR0 ∧ capsW.toList = bcW.2) ∧
    (Pre K ρ sJA ∧ Rel K ρ φ id sJA sR0 ∧ Kept sJM sJA ∧ Reserved 1 sJA ∧ MarksAre 1 (entrySnapshot bcW sR0) sJA.env) := by
  refine ⟨⟨Nat.zero_lt_one, pre_M K ρ hΓ hnl, rel_M K ρ φ, ?_, rfl⟩,
    ⟨pre_A K ρ hΓ hnl, rel_A K ρ φ, kept_JA, ⟨by decide, notOcc_JA⟩, marks_JA⟩⟩
  rw [hΓ]; exact sgood_sR0 K.dm φ

/-- **`ReservedKeptG` at `W1`**: the arm and the drops (`end_arm`) keep `1` reserved and its marks. -/
theorem reservedKept_W1 : (Reserved 1 sJA) ∧ (Reserved 1 sJX ∧ ∀ x, x ∈ Env.sitesOf sJX.env 1 ↔ x ∈ Env.sitesOf sJA.env 1) :=
  ⟨⟨by decide, notOcc_JA⟩, ⟨by decide, notOcc_JX⟩, fun x => by rw [sites_JX1, sites_JA1]⟩

/-- **`JoinDropG` at `W1`** (its borrow-typed instance, admitted by lead75's restatement: the hypothesis "the match's
declared type is not a borrow" could not be met here, and no other fact covered the drops of a borrow-typed match):
hypotheses after the arm (`sJX`, `vR` in flight, related to `sR2`); the drops leave the state (`end_drop`); conclusion:
the reference's strict test, and `Pre` and the relation to `joinDrop … sR2 = sR2`, under no extension. -/
theorem joinDrop_W1 (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) (hd : DecJ K.D) :
    (Pre K ρ (sJX.withTempT vR (some (.tRef .tNat))) ∧ Rel K ρ φ id (sJX.withTempT vR (some (.tRef .tNat))) sR2 ∧
      Strict.SGood K.dm K.Γ φ sR2 ∧ meanV K ρ (fun l => φ (id l)) rJ.2 vR = rJ.1 ∧ StrAgree K ρ (.tRef .tNat) rJ.2 ∧
      rJ.2.label = (Value.heldLabel vR).map id) ∧
    (JoinDropOk K φ (movedPlaces φ sR0) tM sR2 ∧ Form.Ext K ρ id sJX sJX ρ K.Δ id ∧ Kept sJX sJX ∧
      Pre K ρ (sJX.withTempT vR (some (.tRef .tNat))) ∧
      Rel K ρ φ id (sJX.withTempT vR (some (.tRef .tNat))) (joinDrop K φ (movedPlaces φ sR0) tM sR2)) := by
  rw [movedPlaces_sR0, joinDrop_sR2 hd]
  exact ⟨⟨pre_X K ρ hΓ hnl _, rel_X K ρ φ _, hΓ ▸ sgood_sR2 K.dm φ, meanV_W1 K ρ φ, strAgree_W1 K ρ, rfl⟩,
    ⟨joinDropOk_sR2 hd, Form.Ext.refl K ρ id sJX, Kept.rfl' sJX, pre_X K ρ hΓ hnl _, rel_X K ρ φ _⟩⟩

/-- **`JoinLendG` at `W1`**: hypotheses after the drops (`sJX`, the result `vR` in flight, related to `sR2 =
joinDrop … sR2`), `1` reserved with the snapshot's marks; the lending returns `vR` and leaves `sJE` (`val_lend`,
`end_lend`); conclusion: `Pre` and the relation to the reference's `entryLend` (`sR4`). Before D386 the conclusion's
relation was FALSE here (`JoinSites.not_rel_E`). -/
theorem joinLend_W1 (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) :
    (capsW.toList = bcW.2 ∧ Pre K ρ (sJX.withTempT vR (some (.tRef .tNat))) ∧
      Rel K ρ φ id (sJX.withTempT vR (some (.tRef .tNat))) sR2 ∧ Strict.SGood K.dm K.Γ φ sR2 ∧
      meanV K ρ (fun l => φ (id l)) rJ.2 vR = rJ.1 ∧ StrAgree K ρ (.tRef .tNat) rJ.2 ∧
      rJ.2.label = (Value.heldLabel vR).map id ∧ Reserved 1 sJX ∧ MarksAre 1 (entrySnapshot bcW sR0) sJX.env) ∧
    (Kept sJX sJE ∧ Pre K ρ (sJE.withTempT vR (some (.tRef .tNat))) ∧
      Rel K ρ φ id (sJE.withTempT vR (some (.tRef .tNat))) (entryLend bcW (entrySnapshot bcW sR0) rJ.2.label sR2)) := by
  refine ⟨⟨rfl, pre_X K ρ hΓ hnl _, rel_X K ρ φ _, ?_, meanV_W1 K ρ φ, strAgree_W1 K ρ, rfl, ⟨by decide, notOcc_JX⟩,
    marks_JX⟩, ⟨kept_XE, pre_E K ρ hΓ hnl _, ?_⟩⟩
  · rw [hΓ]; exact sgood_sR2 K.dm φ
  · rw [snap_W1, show rJ.2.label = some 0 from rfl, entryLend_sR2]; exact rel_E K ρ φ _

end

end Ochr.Meaning.Regress.JoinFacts
