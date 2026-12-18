import Ochr.Meaning.Steps.Statements
import Ochr.Meaning.PosLib
import Ochr.Meaning.SitesFollow

/-!
# The relation that lets steps compose (docs/31, D20 item 1; second lead, 2026-11-13)

Every step statement of `Statements.lean` runs the reference from `SM' K ρ st`, the checker's own
state read as a reference state, and concludes `Below (MState.mean … st') s'.toMean`. Two faults,
both of the statements:

1. **It does not compose.** After a first step the reference is in its own state `s'`, not in
   `SM' st'`, and the second step's statement says nothing about a run from `s'`.
2. **It is false wherever a borrow was held** (`Regress/StaleTemp.lean`, kernel-checked on the
   reference's side, the checker's by `#guard`): `Below` reads every position, the reference
   parks borrows in temporaries the checker does not have, and `err ⊑ ⊥` is false.

The repair chosen is the **simulation form**: a step is stated from ANY reference state `s`
related to the checker's state (`Rel`), and concludes `Rel` of the two states after. Then
sequencing is by construction (`sim_seq`), and no lemma "the run is monotone in the state" is
needed. That lemma was the alternative; it is false for the relation `Below` (two states can be
`Below`-related with a witness future that is not the one an [End] would fix: the lower reads
`5` where the upper's holder holds `7`, and a read gives `5` against `7`), and for an
ends-generated relation it needs the run to fail on a forgotten holder, which a write through
`*r` does not (`Sem.updAt` at a `deref` of `⊥`). In the simulation form the checker's own run is
a hypothesis, and the checker never uses a holder it has ended.

`Rel` (rebuilt on main's D90/D91, docs/31 D29) has five parts, each forced by a counterexample:

* `skel`: the same frames and, in each, the same bindings with the same types (meaning, Π-shape,
  data) and readings. `Below` relates meanings only; two states with the same meanings and
  different binding counts resolve `var 0` to different positions, and one whose bindings have
  lost their Π-shapes fails every call through a variable (docs/31 D22: the shape was first left
  out).
* `fresh`, with the renaming `π` of the checker's labels to the reference's: the two runs do
  NOT issue the same labels, and cannot be made to. The checker runs an erased term on a private
  copy and keeps the label counter (D37), so a proof that borrows consumes labels; the reference
  does not run a proof at all (the audit's A3), and its run could fail if it did. So shapes and
  futures are compared through `π`, and a step extends `π` at the labels it issues. The clause
  ranges over the labels that OCCUR in the checker's state: over every label below its counter
  it had no renaming after a statement that borrows (docs/31 D23, `Regress/CopyLabels.lean`).
* `sim`: the same meanings (EQUAL: docs/31 D24), the same holders both ways, the same borrows in
  flight, at every future that agrees with the run's off the live labels (a binding of an inert
  loan is the constant `φ ℓ` in the reference and `ψ ℓ` in the checker's state, D20 item 2).
* `inj`: `π` is one to one on the live labels, so the two have the same live borrows.
* `sites`: each live borrow is lent at the same places, as a fill or as a loan, on both sides
  (docs/31 D29): what the reference's [Access] reads, as the checker's reads its values.

Until main's D90 the checker could end a borrow early, at the generic call, where an instance did
not, and the relation carried the list of such borrows and a loan witness pinning the reference
state where an early-ended label had another value (D25, D27; deleted, D29). Since D90 when a
borrow ends is a decision every run shares, and the reference reads lending statically as the
checker does; every read the reference run makes of its state is at a future the relation
compares, so the relation determines the run.

**Status.** Proved here, on the relation of D29: `Rel.start` (the checker's state read as a
reference state simulates it, with no hypothesis), `sim_seq` (steps in this form compose) and
`Rel.private_copy` (the relation survives a private copy, reference state and renaming
unchanged). The statements in the simulation form are in `Statements.lean`.
-/

namespace Ochr.Meaning.Steps
open Ochr Ochr.Meaning

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **The relation holds at the start**: the checker's state read as a reference state simulates
it, with no renaming. (Until D29 this needed the loan witness at the state as a hypothesis, which
failed at open dependent values; with static lending the sites of the state read as a reference
state are the checker's by definition, `MState.sstate`'s `lent`.) -/
theorem Rel.start (st : MState)
    (hrec : ∀ l, (SM' K ρ st).Live l → ((SM' K ρ st).heldMem l).whole ∧ (SM' K ρ st).heldMem l ∈ₛ[K.dm.read] holderTy (SM' K ρ st) l)
    -- lead126: the start state's held values sound, and its temporaries' borrows holding contents (`Rel.vok`,
    -- `Rel.tempBorrow`): what the start's caller has of the values it places
    (hvok : ∀ ψ, RelF φ (SM' K ρ st) ψ ∧ TypedLive K (SM' K ρ st) ψ → ∀ cl v, HeldAt st cl v →
      Strict.VOk K ρ (fun l => ψ (id l)) cl v)
    (htb : ∀ (f i : Nat) (fr : Frame) (v : Value), st.env[f]? = some fr → fr.temps[i]? = some v → TempOk v) :
    Rel K ρ φ id st (SM' K ρ st) where
  records := hrec
  vok := hvok
  tempBorrow := htb
  skel := rfl
  fresh := fun _ h _ => h
  sim := ⟨fun ψ _ p _ => by
      show _ = (MState.sstate K.dm K.M K.Γ ρ st).valAt p ψ
      rw [sstate_valAt]; rfl,
    fun _ _ _ h => h,
    fun _ l' _ h => ⟨l', h, rfl⟩,
    fun f i l h => ⟨i, h, fun ψ _ => by
      show _ = (MState.sstate K.dm K.M K.Γ ρ st).valAt (.temp f i) ψ
      rw [sstate_valAt]; rfl⟩,
    fun f j l' h => ⟨j, l', h, rfl⟩⟩
  inj := fun _ _ _ _ h => h
  sites := fun _ _ _ => Iff.rfl
  holders := fun p l h => by
    show p ∈ (MState.sstate K.dm K.M K.Γ ρ st).positions
    rw [sstate_positions]
    exact mem_allPos_of_shape (l := l) h

/-- **The relation at the start, where the checker's state holds no borrow** (the form every caller
of `Rel.start` had: no record is asked). -/
theorem Rel.start_noLive (st : MState) (h : ∀ l, (SM' K ρ st).Live l → False)
    (hvok : ∀ ψ, RelF φ (SM' K ρ st) ψ ∧ TypedLive K (SM' K ρ st) ψ → ∀ cl v, HeldAt st cl v →
      Strict.VOk K ρ (fun l => ψ (id l)) cl v)
    (htb : ∀ (f i : Nat) (fr : Frame) (v : Value), st.env[f]? = some fr → fr.temps[i]? = some v → TempOk v) : Rel K ρ φ id st (SM' K ρ st) :=
  Rel.start K ρ φ st (fun l hl => absurd hl (h l)) hvok htb

/-! ### A private copy (docs/31 D23; prerequisite (b) of the migration)

The checker runs a statement (a type, a proof, an erased term) on a private copy of its state and
then restores the snapshot (`restoreKeep`), keeping the name counters, the records and the types
of the unknowns created inside. The reference does not run a proof at all and runs a type on a
copy it discards, counter included. So after a statement the checker has issued labels the
reference has not, and the relation must survive with the reference state UNTOUCHED and the SAME
renaming. It does, because a label issued inside a copy occurs nowhere after it: Ω is the
snapshot's, and the records and types that survive hold no loan at all ((WF11)). -/

/-- What `restoreKeep` leaves: the snapshot's Ω and goal, the copy's counters and records. -/
theorem restoreKeep_spec (saved cur st' : MState) (fuel : Nat) (h : Runs (restoreKeep saved) cur fuel () st') :
    st'.env = saved.env ∧ st'.goal = saved.goal ∧ st'.inds = saved.inds ∧
    st'.nextLoan = cur.nextLoan ∧ st'.neutrals = cur.neutrals ∧ st'.etaRefs = cur.etaRefs := by
  obtain ⟨L, left, log, h⟩ := h
  unfold restoreKeep at h
  have e : ∀ (g : MState → MState), runMachineL (modify g : M Unit) cur fuel L = (.ok () (g cur), fuel, L) :=
    fun _ => rfl
  rw [e] at h
  simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
  obtain ⟨⟨-, rfl⟩, -, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The values a checker state holds, frame by frame (bindings' contents and temporaries; lead126). -/
def _root_.Ochr.MState.heldVals (st : MState) : List Value :=
  st.env.toList.flatMap fun fr => fr.binds.toList.map (·.val) ++ fr.temps.toList

theorem HeldAt.mem_heldVals {st : MState} {cl : Bool} {v : Value} (h : HeldAt st cl v) : v ∈ st.heldVals := by
  cases h with
  | bind hf hb =>
    simp only [MState.heldVals, List.mem_flatMap, List.mem_append, List.mem_map, Array.mem_toList_iff]
    exact ⟨_, Array.mem_of_getElem? hf, .inl ⟨_, Array.mem_of_getElem? hb, rfl⟩⟩
  | temp hf ht =>
    simp only [MState.heldVals, List.mem_flatMap, List.mem_append, Array.mem_toList_iff]
    exact ⟨_, Array.mem_of_getElem? hf, .inr (Array.mem_of_getElem? ht)⟩

/-- **The relation at the start, where the checker's state holds no borrow and its held values are sound at every
future and reading** (lead126: the concrete start states; a number, `()`, a type former, `⊥`, `⋆` are sound by
`VOk`'s clauses alone, an unknown `σ` where `ρ σ ∈ Δ σ`). -/
theorem Rel.start_ok (st : MState) (h : ∀ l, (SM' K ρ st).Live l → False)
    (hv : ∀ v ∈ st.heldVals, (∀ l w, v ≠ .borrow l w) ∧ ∀ (ψ : Future) cl, Strict.VOk K ρ ψ cl v)
    -- lead134 (`Rel.tempBorrow`'s WF-T): the start's caller places no loan and no mark
    (hlf : ∀ v ∈ st.heldVals, v.hasLoanOrMark = false ∧ v.hasBorrow = false) :
    Rel K ρ φ id st (SM' K ρ st) :=
  Rel.start_noLive K ρ φ st h (fun _ _ cl v hh => (hv v hh.mem_heldVals).2 _ cl)
    (fun f i fr w hf ht => TempOk.of_lf (hlf _ (HeldAt.temp hf ht).mem_heldVals).1
      (hlf _ (HeldAt.temp hf ht).mem_heldVals).2 ((hv _ (HeldAt.temp hf ht).mem_heldVals).1))

/-- `Rel.start_ok` where every held value is a number `0`, `()`, `Nat`, `Unit`, `⊥` or `⋆`. -/
theorem Rel.start_plain (st : MState) (h : ∀ l, (SM' K ρ st).Live l → False)
    (hv : ∀ v ∈ st.heldVals, v = .zero ∨ v = .unit ∨ v = .tNat ∨ v = .tUnit ∨ v = .bot ∨ v = .proof) :
    Rel K ρ φ id st (SM' K ρ st) :=
  Rel.start_ok K ρ φ st h (fun v hm => by
    rcases hv v hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun _ _ e => (by cases e), fun _ _ => (by simp [Strict.VOk])⟩)
    fun v hm => by rcases hv v hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- `Rel.start_ok` where the state holds the unknown `σ0` (sound: the caller's `ρ 0 ∈ Δ 0`, `hρ`) and otherwise values
holding no borrow, sound at every future (lead130: the concrete start states of the columns). -/
theorem Rel.start_abs0 (st : MState) (h : ∀ l, (SM' K ρ st).Live l → False)
    (hv : ∀ v ∈ st.heldVals, v = .abs 0 ∨ ((∀ l w, v ≠ .borrow l w) ∧ ∀ (ψ : Future) cl, Strict.VOk K ρ ψ cl v))
    (hρ : ρ 0 ∈ₛ[K.dm.read] (K.Δ 0).m)
    -- lead134 (`Rel.tempBorrow`'s WF-T): the start's caller places no loan and no mark
    (hlf : ∀ v ∈ st.heldVals, v.hasLoanOrMark = false ∧ v.hasBorrow = false) : Rel K ρ φ id st (SM' K ρ st) :=
  Rel.start_ok K ρ φ st h (fun v hm => by
    rcases hv v hm with rfl | h'
    · exact ⟨fun _ _ e => (by cases e), fun _ _ => by simp only [Strict.VOk]; exact hρ⟩
    · exact h') hlf

/-- In a state with no temporary, a held value is a binding's content (open). -/
theorem heldAt_noTemps {st : MState} (hnt : ∀ fr ∈ st.env, fr.temps = #[]) {cl : Bool} {v : Value}
    (h : HeldAt st cl v) : cl = false ∧ v ∈ st.heldVals := by
  refine ⟨?_, h.mem_heldVals⟩
  cases h with
  | bind _ _ => rfl
  | temp hf ht => rw [hnt _ (Array.mem_of_getElem? hf)] at ht; simp at ht

/-- **`Rel.vok` at a state with no temporary** whose bindings' contents are sound (open) at every future. -/
theorem vok_noTemps {K : RunCtx} {ρ : Assignment} {st : MState} (hnt : ∀ fr ∈ st.env, fr.temps = #[])
    (hv : ∀ v ∈ st.heldVals, ∀ ψ : Future, Strict.VOk K ρ ψ false v) (ψ : Future) (cl : Bool) (v : Value)
    (h : HeldAt st cl v) : Strict.VOk K ρ ψ cl v := by
  obtain ⟨rfl, hm⟩ := heldAt_noTemps hnt h
  exact hv v hm ψ

/-- **`Rel.tempBorrow` at a state with no temporary.** -/
theorem tempBorrow_noTemps {st : MState} (hnt : ∀ fr ∈ st.env, fr.temps = #[]) :
    ∀ (f i : Nat) (fr : Frame) (v : Value), st.env[f]? = some fr → fr.temps[i]? = some v → TempOk v :=
  fun _ _ fr _ hf ht => by rw [hnt fr (Array.mem_of_getElem? hf)] at ht; simp at ht

/-- A label occurs in a state through its Ω alone. -/
theorem occurs_of_env {st st' : MState} (h : st'.env = st.env) (l : Nat) : st'.Occurs l ↔ st.Occurs l := by
  unfold MState.Occurs; rw [h]

/-- **No label issued inside a private copy occurs after it**: with the labels of the snapshot's
Ω below its counter ((WF6), in the form `Occurs`), no label at or above that counter occurs in the
restored state. (Its types and records hold no loan at all: (WF11), a clause of `Good`.) -/
theorem private_copy_no_label (saved cur st' : MState) (fuel : Nat) (h : Runs (restoreKeep saved) cur fuel () st')
    (h6 : ∀ l, saved.Occurs l → l < saved.nextLoan) (l : Nat) (hl : saved.nextLoan ≤ l) : ¬ st'.Occurs l :=
  fun ho => absurd (h6 l ((occurs_of_env (restoreKeep_spec saved cur st' fuel h).1 l).mp ho)) (Nat.not_lt.mpr hl)

/-- **The relation survives a private copy**, with the reference state untouched and the same
renaming: whatever the copy did to the checker's counters and records, if Ω is the snapshot's
(and so are the declarations) the restored state is simulated as the snapshot was. This is the
step of an erased term on the checker's side; with `fresh` as first stated (every label below the
checker's counter) it was false (`Regress/CopyLabels.lean`). -/
theorem Rel.private_copy {π : Nat → Nat} {saved st' : MState} {s : SState} (hr : Rel K ρ φ π saved s)
    (henv : st'.env = saved.env) (h6 : ∀ l, saved.Occurs l → l < saved.nextLoan) : Rel K ρ φ π st' s where
  skel := by
    have e : (SM' K ρ st').env = (SM' K ρ saved).env := by
      simp only [SM', MState.sstate, henv]
    rw [e, henv]; exact hr.skel
  fresh := fun l _ ho => hr.fresh l (h6 l ((occurs_of_env henv l).mp ho)) ((occurs_of_env henv l).mp ho)
  sim := by
    have e : MState.mean K.dm K.M K.Γ ρ st' = MState.mean K.dm K.M K.Γ ρ saved := by
      simp only [MState.mean, henv]
    rw [e]; exact hr.sim
  inj := by rw [henv]; exact hr.inj
  sites := by rw [henv]; exact hr.sites
  holders := hr.holders
  records := hr.records
  vok := hr.vok_env henv
  tempBorrow := hr.tempBorrow_env henv

/-- Steps stated in the simulation form compose: if the first runs from any reference state
related to `st` into one related to `st₁`, and the second from any related to `st₁` into one
related to `st₂`, their sequence runs from any related to `st` into one related to `st₂` (each
under the renaming the step before it hands on). With the `Below` form the second premise is
available only at `SM' st₁`, and this fails. -/
theorem sim_seq {α β : Type 3} (x₁ : SM α) (x₂ : α → SM β) (st st₁ st₂ : MState)
    (h₁ : ∀ s π, Rel K ρ φ π st s → ∃ a s₁ π₁, x₁ s = some (a, s₁) ∧ Rel K ρ φ π₁ st₁ s₁)
    (h₂ : ∀ a s₁ π₁, Rel K ρ φ π₁ st₁ s₁ → ∃ b s₂ π₂, x₂ a s₁ = some (b, s₂) ∧ Rel K ρ φ π₂ st₂ s₂) :
    ∀ s π, Rel K ρ φ π st s → ∃ b s₂ π₂, (x₁ >>= x₂) s = some (b, s₂) ∧ Rel K ρ φ π₂ st₂ s₂ := by
  intro s π hs
  obtain ⟨a, s₁, π₁, e₁, r₁⟩ := h₁ s π hs
  obtain ⟨b, s₂, π₂, e₂, r₂⟩ := h₂ a s₁ π₁ r₁
  refine ⟨b, s₂, π₂, ?_, r₂⟩
  simp only [Bind.bind]
  rw [e₁]
  exact e₂

end

end Ochr.Meaning.Steps
