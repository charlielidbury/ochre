import Ochr.Meaning.Steps.Machine.Clean.IH

/-!
# The call, by hand (mc10, job 1)

`evalCall`'s step: the head evaluated, read through the [Rec] stack (`recHead`, clean by the state's clause since
RULING-mc10-4) and held as a temporary; each argument evaluated (in a statement position on its own copy when the callee is
a statement: `stmtArgIf`) at the hint `argHint` gives (a clean TYPE) or none, and held; then `callFn`, whose role gives
the result a clean value at a clean type and, under the raised erased flag, holding no loan and no mark. The `do` block's
join points are lifted (`extract_lets`) and each walked once (the walk alone timed out: every join point zeta-copied into
the branches before it). A stuck block's call holds its result at the codomain `closeBlock` assembled (`givenCod given`,
a clean value by the role's hypothesis).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

variable {nf : Nat}

/-- **The call's temporaries** (`callTemps`, D115): the head and the arguments read off the frame's last temporaries,
clean values of a clean state. -/
theorem cleanInA_callTemps_vals {A : MState} (f n : Nat) :
    CleanInA A (callTemps f n) (fun r s => ValClean s.absTy.size r.1 ∧ ∀ w ∈ r.2.toList, ValClean s.absTy.size w) := by
  unfold callTemps
  refine cleanInA_get_bind fun s₁ hs₁ => ?_
  have hfr : FrClean s₁.absTy.size s₁.env[f]! := by
    by_cases hf : f < s₁.env.size
    · rw [getElem!_pos s₁.env _ hf]; exact hs₁.clean.frame (Array.getElem_mem_toList ..)
    · rw [getElem!_neg s₁.env _ hf]; exact FrClean.default _
  dsimp only
  split
  · exact cleanInA_bind (cleanInA_err (Q := fun _ _ => False) _) fun _ _ _ h => h.elim
  · rename_i hsz
    refine cleanInA_pure _ fun s hs => ⟨?_, fun w hw => ?_⟩
    · have hlt : s₁.env[f]!.temps.size - (n + 1) < s₁.env[f]!.temps.size := by omega
      rw [getElem!_pos (s₁.env[f]!.temps) _ hlt]
      exact (hfr.1 _ (Array.getElem_mem_toList ..)).1.mono hs.le
    · rw [Array.toList_extract, List.extract_eq_take_drop] at hw
      exact (hfr.1 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))).1.mono hs.le

section CallFnLeaves
open Ochr.Meaning.Steps.Slice Ochr.Meaning.Steps.Machine
variable {A : MState}

theorem keep_kindOf' (fuel : Nat) (B : Value) : Keep (kindOf fuel B) := by
  cases fuel <;> (unfold kindOf; keep_go)
  all_goals exact (Slice.decideKeep _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _

theorem keep_declKind' (fuel : Nat) (T : Value) : Keep (declKind fuel T) := by
  cases fuel <;> (unfold declKind; keep_go)
  all_goals exact keep_kindOf' _ _

@[cleanA] theorem cleanInA_declKind (fuel : Nat) (T : Value) : CleanInA A (declKind fuel T) :=
  cleanInA_of_keep (keep_declKind' fuel T) fun _ _ _ => trivial

end CallFnLeaves

set_option maxHeartbeats 4000000 in
/-- **`evalCall`'s step** (mc10): from the induction hypothesis (`eval`, `argHint`, `stmtCallee`, `callFn`) and the
call's leaves. -/
theorem evalCall_step (ih : MachineCleanIH nf) :
    ∀ (typed : Bool) (f : Term) (as : List Term) (head : Bool) (cls? : Option Nat) (res? : Option DeclInfo) (given : Option (Value × List Value)), ∀ S₀ : MState, TermClean S₀.absTy.size f → (∀ a ∈ as, TermClean S₀.absTy.size a) → (∀ B, givenCod given = some B → ValClean S₀.absTy.size B) → CleanInA S₀ (Ochr.evalCall (nf + 1) typed f as head cls? res? given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧ r.1.anyAtom loanAtom = false ∧ r.1.borrowBelowRoot = false) := by
  intro typed f as head cls? res? given S₀ hf has hg
  unfold Ochr.evalCall
  extract_lets tys0 ws00 ender0 resTy jpR
  have hres : ∀ v, resTy = some v → ValClean S₀.absTy.size v := fun v hv => hg v (by rw [← hv]; rfl)
  clear_value resTy
  have hR : ∀ res (B : MState), B.erasedDepth = S₀.erasedDepth → S₀.absTy.size ≤ B.absTy.size →
      CleanInA B (jpR res) (fun r s' => ValClean s'.absTy.size r.fst ∧ OptTyClean s'.absTy.size r.snd ∧
        Value.anyAtom loanAtom r.fst = false ∧ r.fst.borrowBelowRoot = false) := by
    intro res B hBe hBn
    simp (config := {zeta := false}) only [jpR]
    refine cleanInA_bind (P := fun _ _ => True) ?_ fun argDecls B1 hB1 _ => ?_
    · clean_walk ih
    extract_lets fills
    refine cleanInA_bind (P := fun _ _ => True) ?_ fun _ B2 hB2 _ => ?_
    · clean_walk ih
    refine cleanInA_bind (P := fun _ _ => True) ?_ fun recUid? B3 hB3 _ => ?_
    · clean_walk ih
    extract_lets jpU
    have hU : ∀ u (C : MState), C.erasedDepth = S₀.erasedDepth → S₀.absTy.size ≤ C.absTy.size →
        CleanInA C (jpU u) (fun r s' => ValClean s'.absTy.size r.fst ∧ OptTyClean s'.absTy.size r.snd ∧
          Value.anyAtom loanAtom r.fst = false ∧ r.fst.borrowBelowRoot = false) := by
      intro u C hCe hCn
      simp (config := {zeta := false}) only [jpU]
      refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun want C1 hC1 _ => ?_
      refine cleanInA_get_bind fun s0 hs0 => ?_
      refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun _ C2 hC2 _ => ?_
      have hsz : S₀.absTy.size ≤ C2.absTy.size :=
        Nat.le_trans hCn (Nat.le_trans hC1.le (Nat.le_trans hs0.le hC2.le))
      have hde : C2.erasedDepth = S₀.erasedDepth := hC2.erased.trans (hs0.erased.trans (hC1.erased.trans hCe))
      refine cleanInA_bind (ih.eval typed f none none C2 (hf.mono hsz) (HintClean.none _) (optTyClean_none _))
        fun p C3 hC3 hp => ?_
      obtain ⟨fv, fT⟩ := p
      obtain ⟨hfv, hfT, -, -, hfvr⟩ := hp
      dsimp only
      refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun _ C4 hC4 _ => ?_
      refine cleanInA_bind (cleanInA_recHead' (hfv.mono hC4.le) hfvr) fun fv' C5 hC5 hfv' => ?_
      refine cleanInA_bind (P := fun _ _ => True) (cleanInA_pushTemp _ _ _ hfv'.1 hfv'.2) fun _ C6 hC6 _ => ?_
      have hfv6 : ValClean C6.absTy.size fv' := hfv'.1.mono hC6.le
      have hfT6 : OptTyClean C6.absTy.size fT := hfT.mono (Nat.le_trans hC4.le (Nat.le_trans hC5.le hC6.le))
      refine cleanInA_bind (P := fun _ _ => True) (ih.stmtCallee fv' fT cls? C6 hfv6 hfv'.2 hfT6)
        fun stmt C7 hC7 _ => ?_
      -- the arguments' loop: the values evaluated so far are clean
      have hI : CMono (fun (acc : Array (Option Value) × Array Value × Array (Option Nat)) (s : MState) =>
          ∀ w ∈ acc.2.1.toList, ValClean s.absTy.size w) := fun _ _ _ hn h w hw => (h w hw).mono hn
      have h67 : C6.absTy.size ≤ C7.absTy.size := hC7.le
      refine cleanInA_bind (cleanInA_forIn_list_inv hI _ _ C7 (fun w hw => by simp [ws00] at hw) ?body)
        fun acc C8 hC8 hacc => ?rest
      case body =>
        intro x hx acc B hB hacc
        obtain ⟨⟨a, ad⟩, i⟩ := x
        obtain ⟨tys, ws0, ender⟩ := acc
        have ha : a ∈ as := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hx)).1
        have hsB : S₀.absTy.size ≤ B.absTy.size := Nat.le_trans hsz (Nat.le_trans hC3.le (Nat.le_trans hC4.le
          (Nat.le_trans hC5.le (Nat.le_trans hC6.le (Nat.le_trans h67 hB)))))
        dsimp only
        refine cleanInA_bind (P := fun _ _ => True) (cleanInA_argTakesHint _ _ _ _) fun th B1 hB1 _ => ?_
        have hB1s : B.absTy.size ≤ B1.absTy.size := hB1.le
        split
        refine cleanInA_bind (ih.argHint fv' fT ws0 B1 (hfv6.mono (Nat.le_trans h67 (Nat.le_trans hB hB1s)))
          (hfT6.mono (Nat.le_trans h67 (Nat.le_trans hB hB1s))) fun w hw => (hacc w hw).mono hB1s)
          fun hint B2 hB2 hh' => ?_
        have hh : HintClean B2.absTy.size hint := HintClean.of_optTyClean hh'
        rotate_left
        refine cleanInA_bind (cleanInA_pure (Q := fun h _ => h = none) none fun _ _ => rfl)
          fun hint B2 hB2 hn => ?_
        have hh : HintClean B2.absTy.size hint := by rw [hn]; exact HintClean.none _
        rotate_left
        all_goals
          have hB2s : B.absTy.size ≤ B2.absTy.size := Nat.le_trans hB1s hB2.le
          refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun _ D1 hD1 _ => ?_
          refine cleanInA_bind (cleanInA_stmtArgIf
              (Q := fun (p : Value × Option Value) s => ValClean s.absTy.size p.1 ∧ p.1.borrowBelowRoot = false)
              (fun _ _ _ h hq => ⟨hq.1.mono h, hq.2⟩) fun D hD =>
              CleanInA.post' (ih.eval typed a hint none D ((has a ha).mono (Nat.le_trans hsB (Nat.le_trans hB2s
                (Nat.le_trans hD1.le hD)))) ((hh.mono (Nat.le_trans hD1.le hD))) (optTyClean_none _))
              fun r s hr => ⟨hr.1, hr.2.2.2.2⟩) fun p D2 hD2 hp => ?_
          refine cleanInA_bind (P := fun _ _ => True) (cleanInA_pushTemp _ _ _ hp.1 hp.2) fun _ D3 hD3 _ => ?_
          refine cleanInA_bind (P := fun _ _ => True) (cleanInA_noteEnders _ _) fun _ D4 hD4 _ => ?_
          refine cleanInA_pure _ fun s hs => ?_
          intro w' hw'
          simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hw'
          have hle : B.absTy.size ≤ s.absTy.size := Nat.le_trans hB2s (Nat.le_trans hD1.le (Nat.le_trans hD2.le
            (Nat.le_trans hD3.le (Nat.le_trans hD4.le hs.le))))
          rcases hw' with hw' | rfl
          · exact (hacc w' hw').mono hle
          · exact hp.1.mono (Nat.le_trans hD3.le (Nat.le_trans hD4.le hs.le))
      case rest =>
        refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun i C9 hC9 _ => ?_
        refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun ws C10 hC10 _ => ?_
        refine cleanInA_bind (P := fun _ _ => True) (cleanInA_enderLoc _ _) fun l C11 hC11 _ => ?_
        have h3 : C3.absTy.size ≤ C11.absTy.size := Nat.le_trans hC4.le (Nat.le_trans hC5.le (Nat.le_trans hC6.le
          (Nat.le_trans h67 (Nat.le_trans hC8.le (Nat.le_trans hC9.le (Nat.le_trans hC10.le hC11.le))))))
        have he : C11.erasedDepth = S₀.erasedDepth := hC11.erased.trans (hC10.erased.trans (hC9.erased.trans
          (hC8.erased.trans (hC7.erased.trans (hC6.erased.trans (hC5.erased.trans (hC4.erased.trans
            (hC3.erased.trans hde))))))))
        refine cleanInA_atLoc (CleanInA.post' (ih.callFn typed fT as.length acc.fst head cls? recUid? res fills want
          s0.deferHere resTy C11 (hfT.mono h3) fun v hv => (hres v hv).mono (Nat.le_trans hsz (Nat.le_trans hC3.le h3)))
          fun r s hr => ⟨hr.1, hr.2.1, hr.2.2⟩)
    clear_value jpU
    have h3 : S₀.absTy.size ≤ B3.absTy.size := Nat.le_trans hBn (Nat.le_trans hB1.le (Nat.le_trans hB2.le hB3.le))
    have e3 : B3.erasedDepth = S₀.erasedDepth := hB3.erased.trans (hB2.erased.trans (hB1.erased.trans hBe))
    split
    · refine cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun u B4 hB4 _ => ?_
      exact hU u B4 (hB4.erased.trans e3) (Nat.le_trans h3 hB4.le)
    · exact hU () B3 e3 h3
  clear_value jpR
  split
  · exact cleanInA_bind (P := fun _ _ => True) (cleanInA_pure _ fun _ _ => trivial)
      fun r B hB _ => hR r B hB.erased hB.le
  · split
    · exact cleanInA_bind (P := fun _ _ => True) (cleanInA_pure _ fun _ _ => trivial)
        fun r B hB _ => hR r B hB.erased hB.le
    · exact cleanInA_bind (P := fun _ _ => True) (by clean_walk ih) fun r B hB _ => hR r B hB.erased hB.le
/-! ### mc14 (job 5 (iii)): two steps by hand, each the generated walk and one closing line (design (α)'s root clause) -/

set_option maxHeartbeats 1000000 in
/-- **`funType?`'s step**: the closure arm's Π-type is built from the closure's parts, a clean TYPE by `tyClean_cloType`
(the head's root clause: a closure holds no borrow at all). -/
theorem funTypeQ_step (ih : MachineCleanIH nf) :
    ∀ (fv : Value) (fT : Option Value), ∀ S₀ : MState, ValClean S₀.absTy.size fv → fv.borrowBelowRoot = false →
      OptTyClean S₀.absTy.size fT →
      CleanInA S₀ (Ochr.funType? (nf + 1) fv fT) (fun r s' => OptTyClean s'.absTy.size r) := by
  intros
  unfold Ochr.funType?; clean_walk ih
  all_goals exact OptTyClean.some' (tyClean_cloType (ValClean.mono ‹_› (by clean_facts; omega)) ‹_›)

set_option maxHeartbeats 1000000 in
/-- **`obsResult`'s step**: the observed borrow's content is pushed as a temporary (no borrow: the result's root clause),
then `borrow_k σw` at the witness, an unknown below the counter (the role `Below?`). -/
theorem obsResult_step (ih : MachineCleanIH nf) :
    ∀ (r : Value) (T : Option Value) (σw? : Option Nat), ∀ S₀ : MState, ValClean S₀.absTy.size r →
      r.borrowBelowRoot = false → OptTyClean S₀.absTy.size T → (∀ σ, σw? = some σ → σ < S₀.absTy.size) →
      CleanInA S₀ (Ochr.obsResult (nf + 1) r T σw?) (fun r s' => ValClean s'.absTy.size r) := by
  intro r T σw? S₀ hr hrb hT hσ
  unfold Ochr.obsResult; clean_walk ih
  all_goals first
    | exact bbr_of_noBorrow ‹_›
    | (have := hσ _ rfl; clean_go)
end Ochr.Meaning.Steps.Form.Master
