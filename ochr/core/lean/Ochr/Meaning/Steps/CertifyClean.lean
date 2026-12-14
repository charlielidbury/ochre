import Ochr.Meaning.Steps.CleanDefs

/-!
# Certifying mode (TRIAL `arch1`): `MachineClean.eval` from the exit's test, with no induction over the block

The checker's certifying mode (`Ochr/Certify.lean`, `Config.certify`) tests "clean" at the exit of every evaluation
against its entry (`certified "eval" (Cert.evalExitPart 4)`, the outermost layer of `eval`). This file shows what a certifying
run gives the proof:
* (ii) the tests are SOUND for the `Prop`s they mirror (`valCleanB_sound`, `tyCleanB_sound`, `stCleanLocB_sound`):
  by unfolding, atom by atom;
* the wrapper's run inversion (`runs_certified`): a successful run of `certified what ok x` from a certifying state is
  a successful run of `x` whose exit passes `ok`;
* (iii) `MachineClean.eval`'s field, in the form the lead lane consumes (`CleanIn`, the anchor `OnAnchorC`), at every
  certifying start (`certify_eval`), and `MachineClean.evalRetLF` likewise (`certify_evalRetLF`): from the two above
  and `eval`'s field of the PROVED `machineGrows` (taken here as the hypothesis `hg`, so that this file imports no
  generated induction). No induction over the block; and NO PRECONDITION on the term, the hint or the given type.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## (ii) The tests are sound -/

theorem cert_loanAtom : Cert.loanAtomB = loanAtom := by
  funext v; cases v <;> rfl

theorem cert_isRefV : Cert.isRefVB = Value.isRefV := by
  funext v; cases v <;> rfl

theorem cert_sensAny (P : Value → Bool) (v : Value) : Cert.sensAnyB P v = v.sensAny P := rfl

theorem cert_rdAny (P : Value → Bool) (v : Value) : Cert.rdAnyB P v = v.rdAny P := rfl

theorem cert_closAny (P : Value → Bool) (v : Value) : Cert.closAnyB P v = v.closAny P := rfl

theorem cert_loanMisplaced (v : Value) : Cert.loanMisplacedB v = v.loanMisplaced := by
  unfold Cert.loanMisplacedB Value.loanMisplaced
  rw [cert_loanAtom, cert_sensAny, cert_rdAny, cert_closAny]

theorem cert_refMisplaced (v : Value) : Cert.sensAnyB Cert.isRefVB v = v.refMisplaced := by
  rw [cert_isRefV, cert_sensAny, refMisplaced_eq_sensAny]

theorem absAboveB_sound {n : Nat} {v : Value} (h : Cert.absAboveB n v = false) : ∀ σ, v.hasAbs σ = true → σ < n := by
  intro σ hσ
  refine Nat.lt_of_not_le fun hle => ?_
  have : v.hasAbs σ = false :=
    anyAtom_false_of (fun a ha => by cases a <;> simp_all [BEq.beq, Value.beq]) h
  rw [this] at hσ; cases hσ

theorem valCleanB_sound {n : Nat} {v : Value} (h : Cert.valCleanB n v = true) : ValClean n v := by
  simp only [Cert.valCleanB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨ha, hr⟩, hl⟩ := h
  exact ⟨absAboveB_sound ha, by rw [← cert_refMisplaced]; exact hr, by rw [← cert_loanMisplaced]; exact hl⟩

theorem tyCleanB_sound {n : Nat} {T : Value} (h : Cert.tyCleanB n T = true) : TyClean n T := by
  simp only [Cert.tyCleanB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hv, hl⟩, hb⟩ := h
  refine ⟨valCleanB_sound hv, fun l => anyAtom_false_of (fun a ha => ?_) hl, hb⟩
  cases a <;> simp_all [Cert.loanAtomB]

theorem rootCleanB_sound {n : Nat} {v : Value} (h : Cert.rootCleanB n v = true) :
    ValClean n v ∧ v.borrowBelowRoot = false := by
  simp only [Cert.rootCleanB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨valCleanB_sound h.1, h.2⟩

theorem optTyCleanB_sound {n : Nat} {T? : Option Value} (h : Cert.optTyCleanB n T? = true) : OptTyClean n T? := by
  intro T e; subst e; exact tyCleanB_sound h

/-- **`StClean`'s soundness lemma** (the globals' clause supplied: the block never writes a global). -/
theorem stCleanLocB_sound {st : MState} (hE : Cert.envCleanB st = true) (hT : Cert.absTyCleanB st = true)
    (hS : Cert.smallCleanB st = true) (hg : ∀ g ∈ st.globals, GDefClean st.absTy.size g) : StClean st := by
  simp only [Cert.envCleanB, Cert.absTyCleanB, Cert.smallCleanB, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hE hT hS
  obtain ⟨⟨⟨⟨⟨hG, hR⟩, hEt⟩, hN⟩, hC⟩, hS⟩ := hS
  refine ⟨fun fr hfr => ?_, fun T hT' => tyCleanB_sound (hT T (Array.mem_def.2 hT')), fun G e => ?_,
    fun σ r hm => ?_, fun σ r hm => ?_, fun m σ hm => ?_, hg, hC, fun r hm => ?_⟩
  · simp only [Env.erase, Array.toList_map, List.mem_map] at hfr
    obtain ⟨fr₀, h₀, rfl⟩ := hfr
    obtain ⟨htm, hbs⟩ := hE fr₀ (Array.mem_def.2 h₀)
    refine ⟨fun v hv => rootCleanB_sound (htm v (Array.mem_def.2 hv)), fun b hb => ?_⟩
    obtain ⟨⟨hv, hty⟩, hlz⟩ := hbs b (Array.mem_def.2 hb)
    refine ⟨rootCleanB_sound hv, fun T e => ?_, fun P ws j e => ?_⟩
    · rw [e] at hty; exact tyCleanB_sound hty
    · rw [e] at hlz
      simp only [Option.all, Bool.and_eq_true, List.all_eq_true] at hlz
      exact ⟨tyCleanB_sound hlz.1, fun w hw => rootCleanB_sound (hlz.2 w hw)⟩
  · rw [e] at hG; exact tyCleanB_sound hG
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hR _ hm
    exact ⟨h1, tyCleanB_sound h2, by rw [← cert_isRefV]; exact h3, h4⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hEt _ hm
    exact ⟨h1, tyCleanB_sound h2, by rw [← cert_isRefV]; exact h3⟩
  · obtain ⟨h1, h2⟩ := hN _ hm
    exact ⟨h1, tyCleanB_sound h2⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hS r hm
    refine ⟨valCleanB_sound h1, h2, fun o ho i e => ?_⟩
    have := h3 o (Array.mem_def.2 ho)
    subst e
    simpa [Option.all] using this

/-! ## The wrapper's run inversion -/

theorem runs_certified {α : Type} {what : String} {ok : MState → α → MState → Bool} {x : M α} {s : MState}
    {b : Nat} {a : α} {s' : MState} (hc : s.cfg.certify ≠ 0) (h : Runs (certified what ok x) s b a s') :
    Runs x s b a s' ∧ ok s a s' = true := by
  obtain ⟨L, left, log, h⟩ := h
  unfold certified at h
  rw [runMachineL_bind, runMachineL_get] at h
  dsimp only at h
  rw [runMachineL_bind] at h
  rcases e : runMachineL x s b L with ⟨o, b₁, L₁⟩
  rw [e] at h
  rcases o with ⟨a₁, s₁⟩ | f | m
  · dsimp only at h
    rw [runMachineL_bind, runMachineL_get] at h
    dsimp only at h
    by_cases hk : ok s a₁ s₁ = true
    · rw [if_neg (by simp [hk]), runMachineL_pure] at h
      cases h
      exact ⟨⟨L, _, _, e⟩, hk⟩
    · rw [if_pos (by simp [hc, hk]), runMachineL_err] at h
      cases h
  · cases h
  · cases h

/-! ## (iii) `eval`'s field, from the test -/

/-- A global clean at a counter is clean at every larger one. -/
theorem GDefClean.mono {n n' : Nat} {g : GDef} (h : GDefClean n g) (hn : n ≤ n') : GDefClean n' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.mono' hn, h2.mono' hn, fun σ T hm => ?_, h4, h5, fun f e => ?_⟩
  · obtain ⟨a, b⟩ := h3 σ T hm; exact ⟨Nat.lt_of_lt_of_le a hn, b.mono' hn⟩
  · obtain ⟨⟨ta, tb, tc⟩, b⟩ := h6 f e
    exact ⟨⟨fun σ hσ => Nat.lt_of_lt_of_le (ta σ hσ) hn, tb, tc⟩, b⟩

/-- `CleanIn` at the runs from a CERTIFYING start (the form a certifying consistency theorem consumes; with the test
always on, the premise `s.cfg.certify = 4` is dropped and this is `CleanIn` itself). -/
def CleanInC (A : MState) {α : Type} (x : M α) (post : α → MState → Prop := fun _ _ => True) : Prop :=
  ∀ s b a s', s.cfg.certify = 4 → OnAnchorC A s → Runs x s b a s' → OnAnchorC A s' ∧ post a s'

/-- **`MachineClean.eval`, from the exit's test** (and `machineGrows`'s field at `eval`, `hg`): at every certifying
start grown from a clean anchor, a successful evaluation ends in a clean state grown from the anchor, with
`MachineClean.eval`'s postcondition and `evalRetLF`'s clause. NO premise on the term, the hint or the given type
(the field asks `TermClean`, `HintClean`, `OptTyClean`: the test does not need them), and no induction over the block. -/
theorem certify_eval (hg : ∀ n typed t hint given, GrowsM (Ochr.eval n typed t hint given))
    (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (A : MState) :
    CleanInC A (Ochr.eval n typed t hint given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      (∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧
        ∀ w ∈ ws, ValClean s'.absTy.size w ∧ w.borrowBelowRoot = false) ∧
      r.1.borrowBelowRoot = false ∧ r.1.anyAtom loanAtom = false) := by
  intro s b r s' hc hA hr
  have hgr : TablesGrow s s' := hg n typed t hint given s b r s' hr
  cases n with
  | zero =>
    obtain ⟨L, left, log, h⟩ := hr
    unfold Ochr.eval at h
    rw [runMachineL_exhausted] at h; cases h
  | succ m =>
    unfold Ochr.eval at hr
    obtain ⟨-, hok⟩ := runs_certified (by rw [hc]; decide) hr
    simp only [hc, Cert.evalExitPart, Cert.evalValueOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true', show ¬ (4 < 2) from by decide, show ¬ (4 < 3) from by decide,
      show ¬ (4 < 4) from by decide, decide_false, Bool.false_or] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hT⟩, hbr⟩, hlf⟩, hcl⟩, hle⟩, her⟩, hsm⟩, hat⟩, henv⟩ := hok
    have hs := hA.clean
    have hst' : StClean s' := stCleanLocB_sound henv hat hsm fun g hgm => by
      rw [hgr.globals] at hgm
      exact (hs.2.2.2.2.2.2.1 g hgm).mono hle
    refine ⟨⟨hA.grows.trans hgr, Nat.le_trans hA.le hle, hA.anchorClean, hst', her.trans hA.erased⟩,
      valCleanB_sound hv, optTyCleanB_sound hT, fun P ws e => ?_, hbr, by rw [← cert_loanAtom]; exact hlf⟩
    rw [e] at hcl
    simp only [Option.all, Bool.and_eq_true, List.all_eq_true] at hcl
    exact ⟨tyCleanB_sound hcl.1, fun w hw => rootCleanB_sound (hcl.2 w hw)⟩

/-- **`MachineClean.evalRetLF`, from the exit's test**, at every certifying start: with no precondition at all (the
field asks a clean state, term, hint and given type), and no induction over the block or growth fact. -/
theorem certify_evalRetLF (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat)
    (r : Value × Option Value) (s' : MState) (hc : s.cfg.certify = 4)
    (hr : Runs (Ochr.eval n typed t hint given) s b r s') : r.1.anyAtom loanAtom = false := by
  cases n with
  | zero =>
    obtain ⟨L, left, log, h⟩ := hr
    unfold Ochr.eval at h
    rw [runMachineL_exhausted] at h; cases h
  | succ m =>
    unfold Ochr.eval at hr
    obtain ⟨-, hok⟩ := runs_certified (by rw [hc]; decide) hr
    simp only [Cert.evalExitPart, Cert.evalValueOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    rw [← cert_loanAtom]; exact hok.1.1.1.1.1.1.2

end Ochr.Meaning.Steps.Form.Master
