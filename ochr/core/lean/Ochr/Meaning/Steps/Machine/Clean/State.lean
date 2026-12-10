import Ochr.Meaning.Steps.Machine.Clean.Neutral

/-!
# Writes of the state that keep it clean, and `mapState` at Ω's values (mc3, 2026-12-06)
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine Ochr.Meaning.DecideScope


theorem toList_modify {α : Type} (a : Array α) (i : Nat) (g : α → α) : (a.modify i g).toList = a.toList.modify i g := by
  simp

theorem valClean_default (n : Nat) : ValClean n (default : Value) := valClean_leaf rfl rfl rfl rfl rfl

theorem FrClean.default (n : Nat) : FrClean n (default : Frame) := by
  show FrClean n ⟨#[], #[], #[]⟩; exact ⟨by simp, by simp⟩

/-- A frame's binding value replaced by a clean one. -/
theorem FrClean.setVal {n : Nat} {fr : Frame} {i : Nat} {w : Value} (h : FrClean n fr) (hw : ValClean n w)
    (hwr : w.borrowBelowRoot = false) :
    FrClean n { fr with binds := fr.binds.modify i ({ · with val := w }) } := by
  refine ⟨h.1, fun b hb => ?_⟩
  simp only [toList_modify] at hb
  rcases mem_modify_cases hb with hb | ⟨b₀, hb₀, rfl⟩
  · exact h.2 b hb
  · exact ⟨⟨hw, hwr⟩, (h.2 b₀ hb₀).2⟩

/-- A frame's temporary replaced by a clean one. -/
theorem FrClean.setTemp {n : Nat} {fr : Frame} {i : Nat} {w : Value} (h : FrClean n fr) (hw : ValClean n w)
    (hwr : w.borrowBelowRoot = false) :
    FrClean n { fr with temps := fr.temps.set! i w } := by
  refine ⟨fun v hv => ?_, h.2⟩
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact h.1 v hv
  · exact ⟨hw, hwr⟩

/-- A clean state with one frame changed by a function that keeps frames clean is clean. -/
theorem StClean.modifyFrame {st : MState} {f : Nat} {g : Frame → Frame} (h : StClean st)
    (hg : ∀ fr, FrClean st.absTy.size fr → FrClean st.absTy.size (g fr)) :
    StClean { st with env := st.env.modify f g } := by
  refine h.of_env fun fr hfr => ?_
  simp only [toList_modify] at hfr
  rcases mem_modify_cases hfr with hfr | ⟨fr₀, h₀, rfl⟩
  · exact Or.inl hfr
  · exact Or.inr (hg fr₀ (h.frame h₀))

/-- A clean state's value at any position (out of range: the default `()`) is clean, and holds no borrow below its root
(mc13). -/
theorem StClean.valAt' {st : MState} (h : StClean st) (p : Pos) :
    ValClean st.absTy.size (valAt st.env p) ∧ (valAt st.env p).borrowBelowRoot = false := by
  have hfr : ∀ f, FrClean st.absTy.size st.env[f]! := fun f => by
    by_cases hf : f < st.env.size
    · rw [getElem!_pos st.env f hf]; exact h.frame (Array.getElem_mem_toList ..)
    · rw [getElem!_neg st.env f hf]; exact FrClean.default _
  cases p with
  | bind f i =>
    unfold Ochr.valAt
    by_cases hi : i < st.env[f]!.binds.size
    · simp only [getElem!_pos st.env[f]!.binds i hi]; exact ((hfr f).2 _ (Array.getElem_mem_toList ..)).1
    · simp only [getElem!_neg st.env[f]!.binds i hi]; exact ⟨valClean_default _, rfl⟩
  | temp f i =>
    unfold Ochr.valAt
    by_cases hi : i < st.env[f]!.temps.size
    · simp only [getElem!_pos st.env[f]!.temps i hi]; exact (hfr f).1 _ (Array.getElem_mem_toList ..)
    · simp only [getElem!_neg st.env[f]!.temps i hi]; exact ⟨valClean_default _, rfl⟩

theorem StClean.valAt_clean {st : MState} (h : StClean st) (p : Pos) : ValClean st.absTy.size (valAt st.env p) :=
  (h.valAt' p).1

theorem StClean.valAt_root {st : MState} (h : StClean st) (p : Pos) : (valAt st.env p).borrowBelowRoot = false :=
  (h.valAt' p).2

/-- **A clean value written at a position keeps the state clean.** -/
theorem StClean.setAtE {st : MState} (h : StClean st) (p : Pos) {w : Value} (hw : ValClean st.absTy.size w)
    (hwr : w.borrowBelowRoot = false) :
    StClean { st with env := Env.setAtE st.env p w } := by
  cases p with
  | bind f i => exact h.modifyFrame fun fr hfr => hfr.setVal hw hwr
  | temp f i => exact h.modifyFrame fun fr hfr => hfr.setTemp hw hwr

/-- The anchor kept by a clean write at a position. -/
theorem OnAnchorC.setAt {B s : MState} (h : OnAnchorC B s) (p : Pos) {w : Value} (hw : ValClean s.absTy.size w)
    (hwr : w.borrowBelowRoot = false) :
    OnAnchorC B { s with env := Env.setAtE s.env p w } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩, h.le, h.anchorClean,
    h.clean.setAtE p hw hwr, h.erased⟩

theorem cleanInA_getAt {A : MState} (p : Pos) :
    CleanInA A (getAt p) (fun v s => ValClean s.absTy.size v) := by
  cases p with
  | bind f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      (hs.clean.valAt_clean (.bind f i)).mono hs'.le
  | temp f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      (hs.clean.valAt_clean (.temp f i)).mono hs'.le

/-- A place's value, with its root clause (mc13). -/
theorem cleanInA_getAt' {A : MState} (p : Pos) :
    CleanInA A (getAt p) (fun v s => ValClean s.absTy.size v ∧ v.borrowBelowRoot = false) := by
  cases p with
  | bind f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      ⟨(hs.clean.valAt_clean (.bind f i)).mono hs'.le, hs.clean.valAt_root (.bind f i)⟩
  | temp f i => unfold getAt; exact cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' =>
      ⟨(hs.clean.valAt_clean (.temp f i)).mono hs'.le, hs.clean.valAt_root (.temp f i)⟩

/-- A write at a position: a clean value holding no borrow below its root (mc13: Ω's root clause). -/
theorem cleanInA_setAt {A : MState} (p : Pos) {w : Value} (hw : ValClean A.absTy.size w)
    (hwr : w.borrowBelowRoot = false) : CleanInA A (setAt p w) := by
  cases p with
  | bind f i => unfold setAt modifyFrame; exact cleanInA_modify fun s hs => hs.setAt (.bind f i) (hw.mono hs.le) hwr
  | temp f i => unfold setAt modifyFrame; exact cleanInA_modify fun s hs => hs.setAt (.temp f i) (hw.mono hs.le) hwr

/-- **`mapState` at Ω's values only** (`types = false`: a loan's fill, [End], `lendEnv`): a function keeping values clean
keeps the state clean. The temporaries' stored types are not touched at `types = false`. -/
theorem cleanInA_mapState_vals {f : Value → M Value} {A : MState}
    (hf : ∀ v B, A.absTy.size ≤ B.absTy.size → ValClean B.absTy.size v → v.borrowBelowRoot = false →
      CleanInA B (f v) (fun w s => ValClean s.absTy.size w ∧ w.borrowBelowRoot = false)) :
    CleanInA A (mapState f false) := by
  unfold mapState
  simp only [Bool.false_eq_true, if_false]
  refine cleanInA_get_bind fun s hs => ?_
  refine cleanInA_bind' (cleanInA_forIn_list _ _ fun p _ b => ?_) fun _ => cleanInA_pure _ fun _ _ => trivial
  refine cleanInA_bind (cleanInA_getAt' p) fun v s₁ hs₁ hv => ?_
  refine cleanInA_bind (hf v s₁ (Nat.le_trans hs.le hs₁.le) hv.1 hv.2) fun w s₂ hs₂ hw => ?_
  exact cleanInA_bind' (cleanInA_setAt p hw.1 hw.2) fun _ => cleanInA_pure _ fun _ _ => trivial

/-- **`lendEnv`** (a lending operation at every value of Ω): PROVED, assumes nothing. -/
theorem cleanInA_lendEnv (n : Nat) (op : LendOp) {A : MState} : CleanInA A (lendEnv n op) := by
  cases n with
  | zero => unfold lendEnv; exact cleanInA_exhausted _
  | succ n => unfold lendEnv; exact cleanInA_mapState_vals fun v B _ hv hvr =>
      cleanInA_and' (cleanInA_lendV n op hv) (cleanInA_lendV_bbr n op hvr)

/-- **`substEnv … false`'s step** (a loan's fill, [End]): from `substV`'s field at the fuel below. -/
theorem substEnv_vals_step {n : Nat} (hV : FSubstV n) (x r : Value) (A : MState) (hx : SubstOk A.absTy.size x r) :
    CleanInA A (Ochr.substEnv (n + 1) x r false) := by
  unfold Ochr.substEnv
  exact cleanInA_mapState_vals fun v B hB hv hvr => (hV x r v B (hx.mono hB) hv hvr).post' fun w s h => ⟨h.1, h.2.2.2.1⟩

/-! ## The types' writes (`mapState … true`) -/

theorem FrClean.setTy {n : Nat} {fr : Frame} {i : Nat} {T : Value} (h : FrClean n fr) (hT : TyClean n T) :
    FrClean n { fr with binds := fr.binds.modify i ({ · with ty := some T }) } := by
  refine ⟨h.1, fun b hb => ?_⟩
  simp only [toList_modify] at hb
  rcases mem_modify_cases hb with hb | ⟨b₀, hb₀, rfl⟩
  · exact h.2 b hb
  · exact ⟨(h.2 b₀ hb₀).1, fun T' e => by cases e; exact hT, (h.2 b₀ hb₀).2.2⟩

theorem FrClean.setLazy {n : Nat} {fr : Frame} {i : Nat} {P : Value} {ws : List Value} {j : Nat} (h : FrClean n fr)
    (hP : TyClean n P) (hws : ∀ w ∈ ws, ValClean n w ∧ w.borrowBelowRoot = false) :
    FrClean n { fr with binds := fr.binds.modify i ({ · with lazyTy := some (P, ws, j) }) } := by
  refine ⟨h.1, fun b hb => ?_⟩
  simp only [toList_modify] at hb
  rcases mem_modify_cases hb with hb | ⟨b₀, hb₀, rfl⟩
  · exact h.2 b hb
  · exact ⟨(h.2 b₀ hb₀).1, (h.2 b₀ hb₀).2.1, fun P' ws' j' e => by cases e; exact ⟨hP, hws⟩⟩

/-- A frame of a clean state (out of range: the default frame) is clean. -/
theorem StClean.frame! {st : MState} (h : StClean st) (f : Nat) : FrClean st.absTy.size st.env[f]! := by
  by_cases hf : f < st.env.size
  · rw [getElem!_pos st.env f hf]; exact h.frame (Array.getElem_mem_toList ..)
  · rw [getElem!_neg st.env f hf]; exact FrClean.default _

theorem FrClean.bind! {n : Nat} {fr : Frame} (h : FrClean n fr) (i : Nat) :
    (∀ T, fr.binds[i]!.ty = some T → TyClean n T) ∧
      ∀ P ws j, fr.binds[i]!.lazyTy = some (P, ws, j) → TyClean n P ∧ ∀ w ∈ ws, ValClean n w ∧ w.borrowBelowRoot = false := by
  by_cases hi : i < fr.binds.size
  · simp only [getElem!_pos fr.binds i hi]; exact (h.2 _ (Array.getElem_mem_toList ..)).2
  · simp only [getElem!_neg fr.binds i hi]
    refine ⟨fun T e => ?_, fun P ws j e => ?_⟩
    · rw [show (Inhabited.default : Binding).ty = none from rfl] at e; cases e
    · rw [show (Inhabited.default : Binding).lazyTy = none from rfl] at e; cases e

theorem StClean.absTy! {st : MState} (h : StClean st) (i : Nat) : TyClean st.absTy.size st.absTy[i]! := by
  by_cases hi : i < st.absTy.size
  · simp only [getElem!_pos st.absTy i hi]; exact h.2.1 _ (Array.getElem_mem_toList ..)
  · simp only [getElem!_neg st.absTy i hi]
    exact tyClean_iff.2 ⟨valClean_default _, by simp [NoLoan, Value.anyAtom, loanAtom, default],
      by simp [Value.hasBorrow, Value.anyAtom, default]⟩

theorem StClean.setAbsTy {st : MState} (h : StClean st) (i : Nat) {T : Value} (hT : TyClean st.absTy.size T) :
    StClean { st with absTy := st.absTy.set! i T } := by
  have hsz : (st.absTy.set! i T).size = st.absTy.size := by simp
  unfold StClean CounterAligned at *
  simp only [hsz]
  refine ⟨h.1, fun U hU => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hU
  rcases List.mem_or_eq_of_mem_set hU with hU | rfl
  · exact h.2.1 U hU
  · exact hT

theorem StClean.setGoal {st : MState} (h : StClean st) {G : Value} (hG : TyClean st.absTy.size G) :
    StClean { st with goal := some G } := by
  unfold StClean CounterAligned at *
  exact ⟨h.1, h.2.1, fun G' e => by cases e; exact hG, h.2.2.2⟩

theorem OnAnchorC.modifyFrame {B s : MState} (h : OnAnchorC B s) (f : Nat) {g : Frame → Frame}
    (hg : ∀ fr, FrClean s.absTy.size fr → FrClean s.absTy.size (g fr)) : OnAnchorC B { s with env := s.env.modify f g } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩, h.le, h.anchorClean,
    h.clean.modifyFrame hg, h.erased⟩

theorem OnAnchorC.setAbsTy {B s : MState} (h : OnAnchorC B s) (i : Nat) {T : Value} (hT : TyClean s.absTy.size T) :
    OnAnchorC B { s with absTy := s.absTy.set! i T } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩,
    by simp only [Array.size_set!]; exact h.le, h.anchorClean, h.clean.setAbsTy i hT, h.erased⟩

theorem OnAnchorC.setGoal {B s : MState} (h : OnAnchorC B s) {G : Value} (hG : TyClean s.absTy.size G) :
    OnAnchorC B { s with goal := some G } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩, h.le, h.anchorClean,
    h.clean.setGoal hG, h.erased⟩

/-- **`withErased`**, in the A-form: the body anchored at the raised state; a monotone postcondition survives. -/
theorem cleanInA_withErased {A : MState} {α : Type} {x : M α} {Q : α → MState → Prop} (hQ : CMono Q)
    (hx : ∀ s, OnAnchorC A s → CleanInA { s with erasedDepth := s.erasedDepth + 1 } x Q) :
    CleanInA A (withErased x) Q :=
  cleanInA_iff.2 (CleanIn.of_at fun s hs => cleanAt_withErased hs.clean hQ ((hx s hs).cleanIn.at hs.clean))

theorem cleanInA_forIn_range {A : MState} {β : Type} (r : Std.Legacy.Range) (b : β) {body : Nat → β → M (ForInStep β)}
    (hb : ∀ a b, CleanInA A (body a b)) : CleanInA A (forIn r b body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact cleanInA_forIn_list _ _ fun a _ b => hb a b

/-! ## The types' walk (`mapState … true`)

Since D163 (main 6eba343f5, merged by mc4) `Ochr.mapState` walks Ω's values, its bindings' stored (and deferred) types,
the unknowns' types and the goal, and NOT the temporaries' stored types (`Frame.tempTys`, read by nothing), which
"clean" does not constrain (`StClean` reads `env.erase`). Before D163 it re-ran its function there too, and mc3 stated
the steps below against a copy without that branch under a hypothesis (`MapStateNoTemps`, RULING-mc3-5); the copy is
now the checker's own text, and the hypothesis is gone. -/

/-- **`mapState`** (with or without types): a function keeping values clean, and types clean, keeps the state clean. -/
theorem cleanInA_mapState {f : Value → M Value} {types : Bool} {A : MState}
    (hf : ∀ v B, A.absTy.size ≤ B.absTy.size → ValClean B.absTy.size v → v.borrowBelowRoot = false →
      CleanInA B (f v) (fun w s => ValClean s.absTy.size w ∧ w.borrowBelowRoot = false))
    (hfT : ∀ T B, A.absTy.size ≤ B.absTy.size → TyClean B.absTy.size T →
      CleanInA B (f T) (fun w s => TyClean s.absTy.size w)) :
    CleanInA A (Ochr.mapState f types) := by
  unfold Ochr.mapState
  refine cleanInA_get_bind fun s hs => ?_
  refine cleanInA_bind' (cleanInA_forIn_list _ _ fun p _ b => ?_) fun _ => ?_
  · refine cleanInA_bind (cleanInA_getAt' p) fun v s₁ hs₁ hv => ?_
    refine cleanInA_bind (hf v s₁ (Nat.le_trans hs.le hs₁.le) hv.1 hv.2) fun w s₂ hs₂ hw => ?_
    refine cleanInA_bind' (cleanInA_setAt p hw.1 hw.2) fun _ => ?_
    split
    · cases p with
      | temp fi i => exact cleanInA_pure _ fun _ _ => trivial
      | bind fi i =>
        simp only
        refine cleanInA_get_bind fun s₃ hs₃ => ?_
        split
        · rename_i T hT
          have hTc := ((hs₃.clean.frame! fi).bind! i).1 T hT
          refine cleanInA_bind (cleanInA_withErased (Q := fun w s => TyClean s.absTy.size w) (cmono_ty (f := fun x => x))
            fun s' hs' => hfT T _ (by clean_facts; simp only at *; omega) (hTc.mono hs'.le)) fun T' s₄ hs₄ hT' => ?_
          refine cleanInA_bind (cleanInA_modify fun s hs => hs.modifyFrame fi fun fr hfr => hfr.setTy (hT'.mono hs.le))
            fun _ s₅ hs₅ _ => ?_
          refine cleanInA_get_bind fun s₆ hs₆ => ?_
          split
          · rename_i P ws j hL
            have hPL := ((hs₆.clean.frame! fi).bind! i).2 P ws j hL
            refine cleanInA_bind (cleanInA_withErased (Q := fun w s => TyClean s.absTy.size w) (cmono_ty (f := fun x => x))
              fun s' hs' => hfT P _ (by clean_facts; simp only at *; omega) (hPL.1.mono hs'.le)) fun P' s₇ hs₇ hP' => ?_
            refine cleanInA_bind (cleanInA_withErased (Q := fun ws' s => ∀ w ∈ ws', ValClean s.absTy.size w ∧
                w.borrowBelowRoot = false)
              (fun _ _ _ hle h w hw => ⟨(h w hw).1.mono hle, (h w hw).2⟩) fun s' hs' => cleanInA_mapM_mono
                (R := fun (w : Value) (B : MState) => A.absTy.size ≤ B.absTy.size ∧ ValClean B.absTy.size w ∧
                  w.borrowBelowRoot = false)
                (S := fun (w : Value) (s : MState) => ValClean s.absTy.size w ∧ w.borrowBelowRoot = false)
                (fun _ _ _ hs h => ⟨Nat.le_trans h.1 hs.le, h.2.1.mono hs.le, h.2.2⟩)
                (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
                (fun w B h => hf w B h.1 h.2.1 h.2.2) ws _ fun w hw => ⟨by clean_facts; simp only at *; omega,
                  ((hPL.2 w hw).1.mono (Nat.le_trans hs₇.le hs'.le)), (hPL.2 w hw).2⟩) fun ws' s₈ hs₈ hws' => ?_
            exact cleanInA_bind' (cleanInA_modify fun s hs => hs.modifyFrame fi fun fr hfr =>
              hfr.setLazy (hP'.mono (Nat.le_trans hs₈.le hs.le)) fun w hw => ⟨(hws' w hw).1.mono hs.le, (hws' w hw).2⟩)
              fun _ => cleanInA_pure _ fun _ _ => trivial
          · exact cleanInA_pure _ fun _ _ => trivial
        · refine cleanInA_get_bind fun s₆ hs₆ => ?_
          split
          · rename_i P ws j hL
            have hPL := ((hs₆.clean.frame! fi).bind! i).2 P ws j hL
            refine cleanInA_bind (cleanInA_withErased (Q := fun w s => TyClean s.absTy.size w) (cmono_ty (f := fun x => x))
              fun s' hs' => hfT P _ (by clean_facts; simp only at *; omega) (hPL.1.mono hs'.le)) fun P' s₇ hs₇ hP' => ?_
            refine cleanInA_bind (cleanInA_withErased (Q := fun ws' s => ∀ w ∈ ws', ValClean s.absTy.size w ∧
                w.borrowBelowRoot = false)
              (fun _ _ _ hle h w hw => ⟨(h w hw).1.mono hle, (h w hw).2⟩) fun s' hs' => cleanInA_mapM_mono
                (R := fun (w : Value) (B : MState) => A.absTy.size ≤ B.absTy.size ∧ ValClean B.absTy.size w ∧
                  w.borrowBelowRoot = false)
                (S := fun (w : Value) (s : MState) => ValClean s.absTy.size w ∧ w.borrowBelowRoot = false)
                (fun _ _ _ hs h => ⟨Nat.le_trans h.1 hs.le, h.2.1.mono hs.le, h.2.2⟩)
                (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
                (fun w B h => hf w B h.1 h.2.1 h.2.2) ws _ fun w hw => ⟨by clean_facts; simp only at *; omega,
                  ((hPL.2 w hw).1.mono (Nat.le_trans hs₇.le hs'.le)), (hPL.2 w hw).2⟩) fun ws' s₈ hs₈ hws' => ?_
            exact cleanInA_bind' (cleanInA_modify fun s hs => hs.modifyFrame fi fun fr hfr =>
              hfr.setLazy (hP'.mono (Nat.le_trans hs₈.le hs.le)) fun w hw => ⟨(hws' w hw).1.mono hs.le, (hws' w hw).2⟩)
              fun _ => cleanInA_pure _ fun _ _ => trivial
          · exact cleanInA_pure _ fun _ _ => trivial
    · exact cleanInA_pure _ fun _ _ => trivial
  · split
    · refine cleanInA_withErased (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) fun s' hs' => ?_
      refine cleanInA_get_bind fun s₁ hs₁ => ?_
      refine cleanInA_bind' (cleanInA_forIn_range _ _ fun i b => ?_) fun _ => ?_
      · refine cleanInA_get_bind fun s₂ hs₂ => ?_
        refine cleanInA_bind (hfT _ s₂ (by clean_facts; simp only at *; omega) (hs₂.clean.absTy! i))
          fun T' s₃ hs₃ hT' => ?_
        exact cleanInA_bind' (cleanInA_modify fun s hs => hs.setAbsTy i (hT'.mono hs.le))
          fun _ => cleanInA_pure _ fun _ _ => trivial
      · refine cleanInA_get_bind fun s₂ hs₂ => ?_
        split
        · rename_i g hg
          have hgc := hs₂.clean.2.2.1 g hg
          refine cleanInA_bind (hfT g s₂ (by clean_facts; simp only at *; omega) hgc) fun g' s₃ hs₃ hg' => ?_
          exact cleanInA_modify fun s hs => hs.setGoal (hg'.mono hs.le)
        · exact cleanInA_pure _ fun _ _ => trivial
    · exact cleanInA_pure _ fun _ _ => trivial

/-! ## `substEnv … true`, `renormAll`, `refine` as steps (from their callees' fields) -/

/-- `substEnv … true`'s field at fuel `n` (as `MachineClean.substEnv` at `types = true`). -/
def FSubstEnvT (n : Nat) : Prop :=
  ∀ (x r : Value) (A : MState), TyClean A.absTy.size r → r.isRefV = false → CleanInA A (Ochr.substEnv n x r true)

/-- `renormAll`'s field at fuel `n`. -/
def FRenormAll (n : Nat) : Prop := ∀ A : MState, CleanInA A (Ochr.renormAll n)

theorem substEnvT_step {n : Nat} (hV : FSubstV n) : FSubstEnvT (n + 1) := by
  intro x r A hr hnr
  have hx : SubstOk A.absTy.size x r := ⟨hr.1, Or.inl ⟨hr, hnr⟩, hr.2.2⟩
  unfold Ochr.substEnv
  exact cleanInA_mapState (fun v B hB hv hvr => (hV x r v B (hx.mono hB) hv hvr).post' fun w s h => ⟨h.1, h.2.2.2.1⟩)
    fun T B hB hT => (hV x r T B (hx.mono hB) hT.1 (bbr_of_noBorrow hT.2.2)).post' fun w s h =>
      tyClean_iff.2 ⟨h.1, h.2.1 (tyClean_iff.1 hT).2.1, h.2.2.2.2 hT.2.2⟩

theorem renormAll_step {n : Nat} (hR : FRenormV n) : FRenormAll (n + 1) := by
  intro A
  unfold Ochr.renormAll
  exact cleanInA_mapState (fun v B _ hv hvr => (hR v B hv hvr).post' fun w s h => ⟨h.1, h.2.2.2.1⟩)
    fun T B _ hT => (hR T B hT.1 (bbr_of_noBorrow hT.2.2)).post' fun w s h =>
      tyClean_iff.2 ⟨h.1, h.2.1 (tyClean_iff.1 hT).2.1, h.2.2.2.2 hT.2.2⟩

theorem StClean.pushRef {st : MState} (h : StClean st) {σ : Nat} {r : Value} (hσ : σ < st.absTy.size)
    (hr : TyClean st.absTy.size r) (hnr : r.isRefV = false) (hlf : r.hasLoanOrMark = false) :
    StClean { st with refs := (σ, r) :: st.refs } := by
  unfold StClean CounterAligned at *
  refine ⟨h.1, h.2.1, h.2.2.1, fun σ' r' hm => ?_, h.2.2.2.2⟩
  rcases List.mem_cons.1 hm with e | hm
  · cases e; exact ⟨hσ, hr, hnr, hlf⟩
  · exact h.2.2.2.1 σ' r' hm

/-- **`refine`'s step**: from `substEnv … true`'s and `renormAll`'s fields at the fuel below; its record is clean by
the precondition (F2's clause: not a borrow type). -/
theorem refine_step {n : Nat} (hS : FSubstEnvT n) (hRA : FRenormAll n) (σ : Nat) (r : Value) (A : MState)
    (hσ : σ < A.absTy.size) (hr : TyClean A.absTy.size r) (hnr : r.isRefV = false) :
    CleanInA A (Ochr.refine (n + 1) σ r) := by
  unfold Ochr.refine
  -- D171's test (the refinement holds no loan and no mark, an internal error): its error arm does not succeed
  dsimp only
  -- main's D178 widened it to a borrow (D176's walk), its message chosen by an inner test: each arm begins with `err`
  by_cases hlt : r.hasLoanMarkOrBorrow = true
  · rw [if_pos hlt]
    split <;> exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
  rw [if_neg hlt]
  have hlf : r.hasLoanOrMark = false := by
    cases e : r.hasLoanOrMark with
    | false => rfl
    | true => exact absurd (Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) r e) hlt
  refine cleanInA_bind (hS (.abs σ) r A hr hnr) fun _ s₁ hs₁ _ => ?_
  refine cleanInA_bind' (cleanInA_modify fun s hs => ⟨⟨hs.grows.globals, hs.grows.inds, hs.grows.size, hs.grows.old,
    hs.grows.nextAbs, hs.grows.nextLoan⟩, hs.le, hs.anchorClean,
    hs.clean.pushRef (by clean_facts; omega) (hr.mono (by clean_facts; omega)) hnr hlf, hs.erased⟩) fun _ => ?_
  refine cleanInA_get_bind fun s₂ hs₂ => ?_
  split
  · exact hRA s₂
  · exact cleanInA_pure _ fun _ _ => trivial

end Ochr.Meaning.Steps.Form.Master
