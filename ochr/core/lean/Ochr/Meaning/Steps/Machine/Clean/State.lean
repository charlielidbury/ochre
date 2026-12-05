import Ochr.Meaning.Steps.Machine.Clean.Neutral

/-!
# Writes of the state that keep it clean, and `mapState` at Ω's values (mc3, 2026-12-06)
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine Ochr.Meaning.DecideScope


theorem toList_modify {α : Type} (a : Array α) (i : Nat) (g : α → α) : (a.modify i g).toList = a.toList.modify i g := by
  simp

theorem valClean_default (n : Nat) : ValClean n (default : Value) := valClean_leaf rfl rfl rfl rfl

theorem FrClean.default (n : Nat) : FrClean n (default : Frame) := by
  show FrClean n ⟨#[], #[], #[]⟩; exact ⟨by simp, by simp⟩

/-- A frame's binding value replaced by a clean one. -/
theorem FrClean.setVal {n : Nat} {fr : Frame} {i : Nat} {w : Value} (h : FrClean n fr) (hw : ValClean n w) :
    FrClean n { fr with binds := fr.binds.modify i ({ · with val := w }) } := by
  refine ⟨h.1, fun b hb => ?_⟩
  simp only [toList_modify] at hb
  rcases mem_modify_cases hb with hb | ⟨b₀, hb₀, rfl⟩
  · exact h.2 b hb
  · exact ⟨hw, (h.2 b₀ hb₀).2⟩

/-- A frame's temporary replaced by a clean one. -/
theorem FrClean.setTemp {n : Nat} {fr : Frame} {i : Nat} {w : Value} (h : FrClean n fr) (hw : ValClean n w) :
    FrClean n { fr with temps := fr.temps.set! i w } := by
  refine ⟨fun v hv => ?_, h.2⟩
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact h.1 v hv
  · exact hw

/-- A clean state with one frame changed by a function that keeps frames clean is clean. -/
theorem StClean.modifyFrame {st : MState} {f : Nat} {g : Frame → Frame} (h : StClean st)
    (hg : ∀ fr, FrClean st.absTy.size fr → FrClean st.absTy.size (g fr)) :
    StClean { st with env := st.env.modify f g } := by
  refine h.of_env fun fr hfr => ?_
  simp only [toList_modify] at hfr
  rcases mem_modify_cases hfr with hfr | ⟨fr₀, h₀, rfl⟩
  · exact Or.inl hfr
  · exact Or.inr (hg fr₀ (h.frame h₀))

/-- A clean state's value at any position (out of range: the default `()`) is clean. -/
theorem StClean.valAt_clean {st : MState} (h : StClean st) (p : Pos) : ValClean st.absTy.size (valAt st.env p) := by
  have hfr : ∀ f, FrClean st.absTy.size st.env[f]! := fun f => by
    by_cases hf : f < st.env.size
    · rw [getElem!_pos st.env f hf]; exact h.frame (Array.getElem_mem_toList ..)
    · rw [getElem!_neg st.env f hf]; exact FrClean.default _
  cases p with
  | bind f i =>
    unfold Ochr.valAt
    by_cases hi : i < st.env[f]!.binds.size
    · simp only [getElem!_pos st.env[f]!.binds i hi]; exact ((hfr f).2 _ (Array.getElem_mem_toList ..)).1
    · simp only [getElem!_neg st.env[f]!.binds i hi]; exact valClean_default _
  | temp f i =>
    unfold Ochr.valAt
    by_cases hi : i < st.env[f]!.temps.size
    · simp only [getElem!_pos st.env[f]!.temps i hi]; exact (hfr f).1 _ (Array.getElem_mem_toList ..)
    · simp only [getElem!_neg st.env[f]!.temps i hi]; exact valClean_default _

/-- **A clean value written at a position keeps the state clean.** -/
theorem StClean.setAtE {st : MState} (h : StClean st) (p : Pos) {w : Value} (hw : ValClean st.absTy.size w) :
    StClean { st with env := Env.setAtE st.env p w } := by
  cases p with
  | bind f i => exact h.modifyFrame fun fr hfr => hfr.setVal hw
  | temp f i => exact h.modifyFrame fun fr hfr => hfr.setTemp hw

/-- The anchor kept by a clean write at a position. -/
theorem OnAnchorC.setAt {B s : MState} (h : OnAnchorC B s) (p : Pos) {w : Value} (hw : ValClean s.absTy.size w) :
    OnAnchorC B { s with env := Env.setAtE s.env p w } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩, h.le, h.anchorClean,
    h.clean.setAtE p hw, h.erased⟩

theorem cleanInA_getAt {A : MState} (p : Pos) :
    CleanInA A (getAt p) (fun v s => ValClean s.absTy.size v) := by
  cases p with
  | bind f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      (hs.clean.valAt_clean (.bind f i)).mono hs'.le
  | temp f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      (hs.clean.valAt_clean (.temp f i)).mono hs'.le

theorem cleanInA_setAt {A : MState} (p : Pos) {w : Value} (hw : ValClean A.absTy.size w) : CleanInA A (setAt p w) := by
  cases p with
  | bind f i => unfold setAt modifyFrame; exact cleanInA_modify fun s hs => hs.setAt (.bind f i) (hw.mono hs.le)
  | temp f i => unfold setAt modifyFrame; exact cleanInA_modify fun s hs => hs.setAt (.temp f i) (hw.mono hs.le)

/-- **`mapState` at Ω's values only** (`types = false`: a loan's fill, [End], `lendEnv`): a function keeping values clean
keeps the state clean. The temporaries' stored types are not touched at `types = false`. -/
theorem cleanInA_mapState_vals {f : Value → M Value} {A : MState}
    (hf : ∀ v B, A.absTy.size ≤ B.absTy.size → ValClean B.absTy.size v →
      CleanInA B (f v) (fun w s => ValClean s.absTy.size w)) :
    CleanInA A (mapState f false) := by
  unfold mapState
  simp only [Bool.false_eq_true, if_false]
  refine cleanInA_get_bind fun s hs => ?_
  refine cleanInA_bind' (cleanInA_forIn_list _ _ fun p _ b => ?_) fun _ => cleanInA_pure _ fun _ _ => trivial
  refine cleanInA_bind (cleanInA_getAt p) fun v s₁ hs₁ hv => ?_
  refine cleanInA_bind (hf v s₁ (Nat.le_trans hs.le hs₁.le) hv) fun w s₂ hs₂ hw => ?_
  exact cleanInA_bind' (cleanInA_setAt p hw) fun _ => cleanInA_pure _ fun _ _ => trivial

/-- **`lendEnv`** (a lending operation at every value of Ω): PROVED, assumes nothing. -/
theorem cleanInA_lendEnv (n : Nat) (op : LendOp) {A : MState} : CleanInA A (lendEnv n op) := by
  cases n with
  | zero => unfold lendEnv; exact cleanInA_exhausted _
  | succ n => unfold lendEnv; exact cleanInA_mapState_vals fun v B _ hv => cleanInA_lendV n op hv

/-- **`substEnv … false`'s step** (a loan's fill, [End]): from `substV`'s field at the fuel below. -/
theorem substEnv_vals_step {n : Nat} (hV : FSubstV n) (x r : Value) (A : MState) (hx : SubstOk A.absTy.size x r) :
    CleanInA A (Ochr.substEnv (n + 1) x r false) := by
  unfold Ochr.substEnv
  exact cleanInA_mapState_vals fun v B hB hv => (hV x r v B (hx.mono hB) hv).post' fun w s h => h.1

/-! ## The temporaries' stored types (RULING-mc3-5) -/

/-- `Ochr.mapState` as the D163 batch changes it (RULING-mc3-5): the same walk, WITHOUT the temporaries' stored types
(`Frame.tempTys`, D104, read by nothing). Copied from `Env.lean`'s `mapState` with its `.temp` branch removed. -/
def mapStateNoTemps (f : Value → M Value) (types : Bool) : M Unit := do
  for p in allPos (← get).env do
    setAt p (← f (← getAt p))
    if types then
      if let .bind fi i := p then
        if let some T := (← get).env[fi]!.binds[i]!.ty then
          let T' ← withErased (f T)
          modifyFrame fi fun fr => { fr with binds := fr.binds.modify i ({ · with ty := some T' }) }
        if let some (P, ws, j) := (← get).env[fi]!.binds[i]!.lazyTy then
          let P' ← withErased (f P)
          let ws' ← withErased (ws.mapM f)
          modifyFrame fi fun fr => { fr with binds := fr.binds.modify i ({ · with lazyTy := some (P', ws', j) }) }
  if types then
    withErased do
      let n := (← get).absTy.size
      for i in [0:n] do
        let T' ← f (← get).absTy[i]!
        modify fun s => { s with absTy := s.absTy.set! i T' }
      if let some g := (← get).goal then
        let g' ← f g
        modify fun s => { s with goal := some g' }

/-- **HYPOTHESIS, FALSE OF THE CHECKER AS IT STANDS** (RULING-mc3-5): `mapState` rewrites no temporary's stored type.
Today's `Ochr.mapState` (`Env.lean`, its `if let .temp fi i := p` branch, lines 709 to 712 at b4c5073d8) re-runs its
function on every temporary's stored type, which "clean" does not constrain (`StClean` reads `env.erase`, so states with
the same kernel are clean alike); the function re-runs sealed programs, and `eval`'s field asks a clean text, so
`substEnv … true`, `refine` and `renormAll` cannot be proved clean against today's code. The checker change in the
D163 batch removes that branch; this is then proved by unfolding (`rfl`). It is here only so the steps can be stated
now; nothing may be concluded from it about today's checker. -/
def MapStateNoTemps : Prop := ∀ (f : Value → M Value) (types : Bool), Ochr.mapState f types = mapStateNoTemps f types

end Ochr.Meaning.Steps.Form.Master
