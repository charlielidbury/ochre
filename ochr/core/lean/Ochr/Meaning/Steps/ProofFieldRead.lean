import Ochr.Meaning.Steps.ProofFieldAttack
import Ochr.Meaning.Steps.Machine.AssignDerefInv
import Ochr.Meaning.Steps.Machine.CheckIndSpec
import Ochr.Meaning.Regress.GenNeutralContent
import Ochr.Meaning.Steps.MasterPlace

/-!
# A named field of a proof: the place-read step after main's D153 (lead52, 2026-11-29; docs/31 D300)

**The fault** (main's D153, found by the checker lane): with `inductive E : Prop := A | B(k : False)`, the core term
`def Bad : False := (let t = A; t.k)`, `t.k` the field place naming `B`'s field `k` of the proof `t` (built by `A`), was
accepted: every field step of `⋆` was `⋆` (`stepV`), typed at the declared type of the field the place names
(`placeType?`), so the checker read `t.k` as `⋆` at `False`.

**What the reference gives there** (kernel-checked below, at every state where the place resolves under a binding
meaning `•`): its read SUCCEEDS. A field of `•` is `•` at the error type (`Sem.stepField`), and the strict read admits
`•` at `err` (`ReadGood`'s second disjunct): `readPlace` gives `(•, err)` (`readPlace_proofField`). Where the table
reads the place as a proof (a field of a proposition typed by a proposition, as `t.k` is), the clause is erased and
gives `(•, prop True)`, the state as it was (`runT_place_proofField_erased`); where it reads it as data, `(•, err)`.
NEITHER is the checker's `⋆` at `False`: the step (`EvalAt` at `.place t.k`, typed) concludes the checker's type
agrees with the reference's (`StrAgree`), which asks `False`'s meaning to be `prop True` (or `err`), so the step was
FALSE at `t.k` before D153. (The handoff of the fifty-first lead read "the strict read fails, the reference has no
result"; that reading is corrected here: `ReadGood` admits `•` at `err`. The step was false by its TYPE, not by a
missing reference result.)

**The checker since D153** (proved below, at every fuel and every state of the class, and pinned by guards on the
merged checker): every read of a named field step taken from `⋆` passes `proofField`, which holds only at a
proposition with ONE constructor whose field it names (`runs_proofField_inv`). So at `t.k` (`E` has two constructors):
no run of `content` (`no_content_tk`), of `readPlace` (`no_readPlace_tk`, through `accessInside`, which reads
`content`) or of the typed type part `placeType?` (`no_placeTypeQ_tk`) succeeds; every successful run of `evalCore` of
a direct place reads it (`PlaceInvD`: the type part, then `readPlace`), so the place-read step's hypothesis cannot
hold at `t.k` (`no_evalCore_tk`, from `PlaceInvD`; `no_readPlace_tk` assumes nothing) and the step is TRUE there,
vacuously. Guarded on the merged checker at the state `stE` (`t ↦ ⋆` at `E`): the typed and the untyped run of `t.k`
are both rejected with D153's message. The whole program (`def Bad : False := (let t = A; t.k)` after the library) is
pinned rejected on `main` (`Examples/Units.lean`, `ProofFields`), and below.
-/

open Ochr.Test in
ochr PFRead {
  inductive E : Prop := A | B(k : False)
}

-- D153 (ii) (docs/31 D302): a match on a proof of a subsingleton with fields, written in the surface
open Ochr.Test in
ochr PFAnd {
  def F (p : And(True, True)) : True := match p { Intro(a, b) => a }
  def G (p : And(True, True)) : Nat := match p { Intro(a, b) => 5 }
}

namespace Ochr.Meaning.Steps.Form.ProofFieldRead

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Slice

/-! ## The checker: what `proofField` guarantees -/

/-- **D153's test passes only at a type with one constructor** (main's D154: `oneCtorField` is `fieldRead?` with its "no"
as the read's error; `fieldRead?` answers "no" at a type with several constructors). -/
theorem runs_oneCtorField_len {d : IndDecl} {i : Nat} {shown many : String} {st st' : MState} {b : Nat}
    {r : String × String × Bool} (h : Runs (Ochr.oneCtorField d i shown many) st b r st') : d.ctors.length = 1 := by
  unfold Ochr.oneCtorField at h
  obtain ⟨e, s₁, b₁, hf, h₁⟩ := Runs.bind_inv h
  rcases e with bar | r'
  · rcases bar with n | ⟨cn, n⟩ | _ <;> exact (runs_err_false h₁).elim
  · unfold Ochr.fieldRead? at hf
    split at hf
    · rename_i cn fields he
      rw [he]; rfl
    · exact absurd (runs_pure_inv hf).1 (by simp)

/-- **`proofField` passes only at a proposition with one constructor, at its constructor** (D153; it reads only). -/
theorem runs_proofField_inv {g : FieldRef} {shown : String} {st st' : MState} {b : Nat} {u : Unit}
    (h : Runs (Ochr.proofField g shown) st b u st') :
    st' = st ∧ ∃ d, st.inds.find? (·.name == g.ty) = some d ∧ d.sort = 0 ∧ d.ctors.length = 1 ∧ g.ctor = 0 := by
  unfold Ochr.proofField at h
  obtain ⟨d, s₁, b₁, hd, h₁⟩ := Runs.bind_inv h
  obtain ⟨rfl, hfd⟩ := runs_lookupInd_inv hd
  have hsort : d.sort = 0 := by
    cases e : (d.sort == 0)
    · simp only [e, Bool.false_eq_true, if_false] at h₁
      obtain ⟨_, _, _, he, -⟩ := Runs.bind_inv h₁
      exact (runs_err_false he).elim
    · simpa using e
  have h₂ := h₁
  simp only [hsort, beq_self_eq_true, if_true] at h₂
  clear h₁
  obtain ⟨_, s₃, b₃, hc, h₃⟩ := Runs.bind_inv h₂
  obtain ⟨r, hc⟩ := runs_discard_inv' hc
  have hk := runs_keep (keep_oneCtorField _ _ _ _) hc
  have hlen : d.ctors.length = 1 ∧ s₃ = s₁ := ⟨runs_oneCtorField_len hc, hk⟩
  obtain ⟨hl, rfl⟩ := hlen
  have hctor : g.ctor = 0 := by
    cases e : (g.ctor == 0)
    · simp only [e] at h₃
      exact (runs_err_false (by simpa using h₃)).elim
    · simpa using e
  simp only [hctor, beq_self_eq_true] at h₃
  obtain ⟨-, rfl⟩ := runs_pure_inv (by simpa using h₃)
  exact ⟨rfl, d, hfd, hsort, hl, hctor⟩

/-- **`content` of a named field of a variable holding `⋆`** (D153): `⋆`, the state unchanged, and `proofField` passed
at the field. -/
theorem runs_content_proofField {i : Nat} {pos : Pos} {g : FieldRef} {st st' : MState} {b : Nat} {v : Value}
    (hpos : ckVarPos st.env i = some pos) (hv : valAt st.env pos = .proof)
    (h : Runs (Ochr.content (.field g (.var i))) st b v st') :
    v = .proof ∧ st' = st ∧
      ∃ d, st.inds.find? (·.name == g.ty) = some d ∧ d.sort = 0 ∧ d.ctors.length = 1 ∧ g.ctor = 0 := by
  unfold Ochr.content at h
  obtain ⟨pos', s₁, b₁, hvp, h₁⟩ := Runs.bind_inv h
  obtain ⟨rfl, hp⟩ := runs_varPos_inv hvp
  rw [hpos] at hp; cases hp
  obtain ⟨w, s₂, b₂, hg, h₂⟩ := Runs.bind_inv h₁
  obtain ⟨rfl, rfl⟩ := Steps.runs_getAt_inv hg
  simp only [List.nil_append] at h₂
  rw [hv] at h₂
  have hpf : Value.proofFieldSteps .proof [.field g] = [g] := rfl
  have hfo : Value.follow .proof [.field g] = some .proof := rfl
  have hbq : (Value.proof == Value.proof) = true := rfl
  simp only [hfo, hpf, hbq, if_true, List.forIn_cons, List.forIn_nil] at h₂
  obtain ⟨_, s₃, b₃, hf, h₃⟩ := Runs.bind_inv h₂
  obtain ⟨rfl, rfl⟩ := runs_pure_inv h₃
  obtain ⟨r, s₄, b₄, hb, h₄⟩ := Runs.bind_inv hf
  obtain ⟨x, s₅, b₅, hpp, h₅⟩ := Runs.bind_inv hb
  have := runs_ppPlace_inv hpp; subst this
  obtain ⟨_, s₆, b₆, hpf', h₆⟩ := Runs.bind_inv h₅
  obtain ⟨rfl, hd⟩ := runs_proofField_inv hpf'
  obtain ⟨rfl, rfl⟩ := runs_pure_inv h₆
  obtain ⟨-, rfl⟩ := runs_pure_inv h₄
  exact ⟨rfl, rfl, hd⟩

/-- [Access]'s path part at a named field of `⋆`: no loan is met on the path, the state unchanged. -/
theorem runs_accessPath_proofField {n i : Nat} {pos : Pos} {g : FieldRef} {st st' : MState} {b : Nat} {u : Unit}
    (hpos : ckVarPos st.env i = some pos) (hv : valAt st.env pos = .proof)
    (h : Runs (accessPath n (.field g (.var i))) st b u st') : st' = st := by
  cases n with
  | zero => unfold accessPath at h; simp only [runs_exhausted_iff] at h
  | succ k =>
    unfold accessPath at h
    simp only [Place.steps, List.nil_append] at h
    rw [runs_get_bind] at h
    obtain ⟨pos', s₁, b₁, hvp, h₁⟩ := Runs.bind_inv h
    obtain ⟨rfl, hp⟩ := runs_varPos_inv hvp
    rw [hpos] at hp; cases hp
    have hf : ∀ env : Env, valAt env pos = .proof → firstLiveLoanOnPath env (valAt env pos) [.field g] = none := by
      intro env he; rw [he]; rfl
    rw [hf _ hv] at h₁
    exact (runs_pure_inv h₁).2

/-- **A read of a named field of `⋆` passes `proofField`** (D153, every fuel): [Access] meets nothing on the path, and
its content part reads the place's `content` (`accessInside`), which checks the field. -/
theorem runs_readPlace_proofField {n i : Nat} {pos : Pos} {g : FieldRef} {st st' : MState} {b : Nat} {v : Value}
    (hpos : ckVarPos st.env i = some pos) (hv : valAt st.env pos = .proof)
    (h : Runs (Ochr.readPlace n (.field g (.var i))) st b v st') :
    ∃ d, st.inds.find? (·.name == g.ty) = some d ∧ d.sort = 0 ∧ d.ctors.length = 1 ∧ g.ctor = 0 := by
  cases n with
  | zero => unfold Ochr.readPlace at h; simp only [runs_exhausted_iff] at h
  | succ k =>
    unfold Ochr.readPlace at h
    obtain ⟨_, s₁, b₁, hap, h₁⟩ := Runs.bind_inv h
    have := runs_accessPath_proofField hpos hv hap; subst this
    obtain ⟨_, s₂, b₂, hai, -⟩ := Runs.bind_inv h₁
    cases k with
    | zero => unfold accessInside at hai; simp only [runs_exhausted_iff] at hai
    | succ k' =>
      unfold accessInside at hai
      obtain ⟨w, s₃, b₃, hc, -⟩ := Runs.bind_inv hai
      exact (runs_content_proofField hpos hv hc).2.2

/-- **The typed read's type part passes `proofField` too** (D153, every fuel): at a named field of a variable whose
stored type is the field's proposition, `placeType?` reads the parent's stored type, finds the declaration a
proposition, and checks the field. -/
theorem runs_placeTypeQ_proofField {n i : Nat} {g : FieldRef} {ps : List Value} {d : IndDecl} {st st' : MState}
    {b : Nat} {r : Option Value}
    (hty : ∀ f j bd, ckVarPos st.env i = some (.bind f j) → st.env[f]?.bind (fun fr : Frame => fr.binds[j]?) = some bd →
      bd.ty = some (.tInd g.ty ps))
    (hd : st.inds.find? (·.name == g.ty) = some d) (hs : d.sort = 0)
    (h : Runs (Ochr.placeType? n (.field g (.var i))) st b r st') : d.ctors.length = 1 ∧ g.ctor = 0 := by
  cases n with
  | zero => unfold Ochr.placeType? at h; simp only [runs_exhausted_iff] at h
  | succ k =>
    unfold Ochr.placeType? at h
    obtain ⟨o, s₁, b₁, hq, h₁⟩ := Runs.bind_inv h
    obtain ⟨rfl, rfl⟩ := runs_placeTypeQ_var_gen hty hq
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h₁
    obtain ⟨d', s₂, b₂, hl, h₂⟩ := Runs.bind_inv h₁
    obtain ⟨rfl, hd'⟩ := runs_lookupInd_inv hl
    rw [hd] at hd'; cases hd'
    simp only [hs, beq_self_eq_true, if_true] at h₂
    obtain ⟨x, s₃, b₃, hpp, h₃⟩ := Runs.bind_inv h₂
    have := runs_ppPlace_inv hpp; subst this
    obtain ⟨_, s₄, b₄, hpf, -⟩ := Runs.bind_inv h₃
    obtain ⟨-, d', hd', -, hl', hc⟩ := runs_proofField_inv hpf
    rw [hd] at hd'; cases hd'
    exact ⟨hl', hc⟩

/-! ## At a declaration with other than one constructor (`t.k`, `E : Prop := A | B(k : False)`): no read -/

section
variable {i : Nat} {pos : Pos} {g : FieldRef} {d : IndDecl} {st : MState}

/-- **No read of a named field of `⋆` at a proposition with other than one constructor**, at any fuel. -/
theorem no_readPlace_proofField (hpos : ckVarPos st.env i = some pos) (hv : valAt st.env pos = .proof)
    (hd : st.inds.find? (·.name == g.ty) = some d) (hc : d.ctors.length ≠ 1) {n b : Nat} {v : Value} {st' : MState} :
    ¬ Runs (Ochr.readPlace n (.field g (.var i))) st b v st' := fun h => by
  obtain ⟨d', hd', -, hl, -⟩ := runs_readPlace_proofField hpos hv h
  rw [hd] at hd'; cases hd'; exact hc hl

/-- **No typed type part there either**, at any fuel and wanted flag (the variable's stored type the field's
proposition). -/
theorem no_placeTyPart_proofField {ps : List Value}
    (hty : ∀ f j bd, ckVarPos st.env i = some (.bind f j) → st.env[f]?.bind (fun fr : Frame => fr.binds[j]?) = some bd →
      bd.ty = some (.tInd g.ty ps))
    (hd : st.inds.find? (·.name == g.ty) = some d) (hs : d.sort = 0) (hc : d.ctors.length ≠ 1)
    {n b : Nat} {want : Bool} {T? : Option Value} {st' : MState} :
    ¬ Runs (Master.placeTyPart n true want (.field g (.var i))) st b T? st' := fun h => by
  unfold Master.placeTyPart at h
  obtain ⟨T, s₁, b₁, hT, -⟩ := Runs.bind_inv h
  obtain ⟨T', hT', -⟩ := Runs.map_inv hT
  cases n with
  | zero => unfold Ochr.placeType at hT'; simp only [runs_exhausted_iff] at hT'
  | succ k =>
    unfold Ochr.placeType at hT'
    obtain ⟨o, s₂, b₂, hq, -⟩ := Runs.bind_inv hT'
    exact hc (runs_placeTypeQ_proofField hty hd hs hq).1

/-- **The place-read step's hypothesis cannot hold there** (D153), typed or untyped, at every fuel, hint and wanted
flag: from the stated checker fact `PlaceInvD` (a direct place's run is its type part, then `readPlace`), the typed
type part fails (`no_placeTyPart_proofField`), the untyped one fails where it is wanted (`placeType?`), and the read
fails (`no_readPlace_proofField`). -/
theorem no_evalCore_proofField (hPI : Master.PlaceInvD) {ps : List Value}
    (hpos : ckVarPos st.env i = some pos) (hv : valAt st.env pos = .proof)
    (hty : ∀ f j bd, ckVarPos st.env i = some (.bind f j) → st.env[f]?.bind (fun fr : Frame => fr.binds[j]?) = some bd →
      bd.ty = some (.tInd g.ty ps))
    (hd : st.inds.find? (·.name == g.ty) = some d) (hs : d.sort = 0) (hc : d.ctors.length ≠ 1)
    {m b : Nat} {typed : Bool} {hint : Option Value} {v : Value} {T? : Option Value} {st' : MState} :
    ¬ Runs (Ochr.evalCore (m + 1) typed (.place (.field g (.var i))) hint) st b (v, T?) st' := fun h => by
  obtain ⟨n, st₁, b₁, b₂, rfl, hT, hR⟩ := hPI m typed _ hint st st' b v T? (by simp [Place.Direct]) h
  cases typed with
  | true => exact no_placeTyPart_proofField hty hd hs hc hT
  | false =>
    unfold Master.placeTyPart at hT
    cases hw : st.wantHere with
    | true =>
      simp only [hw, Bool.false_eq_true, if_false, if_true] at hT
      obtain ⟨T, s₁, b₃, hT1, -⟩ := Runs.bind_inv hT
      exact hc (runs_placeTypeQ_proofField hty hd hs hT1).1
    | false =>
      simp only [hw, Bool.false_eq_true, if_false] at hT
      obtain ⟨T, s₁, b₃, hT1, h₂⟩ := Runs.bind_inv hT
      obtain ⟨rfl, rfl⟩ := runs_pure_inv hT1
      obtain ⟨-, rfl⟩ := runs_pure_inv h₂
      exact no_readPlace_proofField hpos hv hd hc hR

end

/-! ## The reference at a named field of `•` -/

/-- The strict read admits `•` at the error type (`ReadGood`'s second disjunct). -/
theorem readGood_proof_err (R : DataRead) : ReadGood R TyM.err .proof := Or.inr ⟨rfl, Or.inr rfl⟩

section
variable (K : RunCtx) (φ : Future) (p : Place) (s : SState) (pos : Pos) (g : FieldRef) (sts : List Step)

/-- **The reference's copying read of a named field of `•` SUCCEEDS**, with `•` at the error type (the handoff's
"the strict read fails" corrected: `ReadGood` admits `•` at `err`). -/
theorem readPlace_proofField (hr : resolve s p = some (pos, .field g :: sts))
    (hv : (s.access pos (dataHit (.field g :: sts))).valAt pos
      ((s.access pos (dataHit (.field g :: sts))).typedFuture φ) = .proof) :
    readPlace K φ p true s =
      some ((.proof, { (TyS.plain TyM.err) with label := none }), s.access pos (dataHit (.field g :: sts))) := by
  unfold readPlace
  rw [ProofFieldAtk.contentOf_proofField K φ p s pos g sts hr hv]
  simp only [Option.bind_eq_bind, Option.bind_some, Sem.whole, not_true_eq_false, if_false]
  have hg : ReadGood K.dm.read (TyS.plain TyM.err).m .proof := readGood_proof_err K.dm.read
  rw [if_neg (fun h => h hg), if_pos trivial]

/-- **Where the table reads the place as a proof, the reference's read gives `•` at `prop True`, the state as it was**
(`SM.erasedIf`: it runs the read, and a proof is its result); its strict ends (`ContentOk`) as an entry condition. -/
theorem runT_place_proofField_erased (ρ : Assignment) (tl : Bool) (hint : TyS) (fl₁ : Bool)
    (hfl : K.D.flags (scopeOf s) (.place p) = (fl₁, true))
    (hcp : K.D.copy (K.D.placeDecl (scopeOf s) p) = true) (hok : ContentOk K φ p s)
    (hr : resolve s p = some (pos, .field g :: sts))
    (hv : (s.access pos (dataHit (.field g :: sts))).valAt pos
      ((s.access pos (dataHit (.field g :: sts))).typedFuture φ) = .proof) :
    runT K ρ φ tl hint (.place p) s = some ((.proof, .plain (TyM.prop True)), s) := by
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf s) _) _ s = _
  rw [hfl, hcp]
  unfold SM.erasedIf SM.guarded
  simp only [if_pos hok, readPlace_proofField K φ p s pos g sts hr hv, if_true]

/-- **Where it reads it as data, `•` at the error type.** -/
theorem runT_place_proofField_data (ρ : Assignment) (tl : Bool) (hint : TyS)
    (hfl : K.D.flags (scopeOf s) (.place p) = (false, false))
    (hcp : K.D.copy (K.D.placeDecl (scopeOf s) p) = true) (hok : ContentOk K φ p s)
    (hr : resolve s p = some (pos, .field g :: sts))
    (hv : (s.access pos (dataHit (.field g :: sts))).valAt pos
      ((s.access pos (dataHit (.field g :: sts))).typedFuture φ) = .proof) :
    runT K ρ φ tl hint (.place p) s =
      some ((.proof, { (TyS.plain TyM.err) with label := none }), s.access pos (dataHit (.field g :: sts))) := by
  rw [Master.runT_place K ρ φ tl hint p s hfl, hcp]
  unfold SM.guarded
  rw [if_pos hok, readPlace_proofField K φ p s pos g sts hr hv]

end

/-! ## The regression: `t.k` at `E : Prop := A | B(k : False)` -/

/-- `inductive E : Prop := A | B(k : False)`, as declared. -/
def declE : IndDecl := { name := "E", sort := 0, ctors := [("A", []), ("B", [("k", .tind "False" [])])] }
/-- `B`'s field `k`, named. -/
def gK : FieldRef := ⟨"E", 1, 0, "k"⟩
/-- The place `t.k`. -/
def tk : Place := .field gK (.var 0)
/-- `t ↦ ⋆` at `E`, as `let t = A` binds it. -/
def bT : Binding := { hint := ⟨"t"⟩, ty := some (.tInd "E" []), val := .proof, decl := .prop }
/-- The library's `False`. -/
def declFalse : IndDecl := { name := "False", sort := 0, ctors := [] }
/-- One frame holding `t`, the declarations `False` and `E`. -/
def stE : MState := { env := #[{ binds := #[bT] }], inds := [declFalse, declE] }

/-- The message of a failed run, if it failed. -/
def errOf {α : Type} (f : M α) (st : MState) (fuel : Nat) : Option String :=
  match runMachine f st fuel with
  | (.fail (.error m _), _, _) => some m
  | _ => none

-- the merged checker: the TYPED run of `t.k` is rejected by D153 (the type part's `proofField`), the UNTYPED run too
-- (the read's `content`), and the read alone
#guard errOf (Ochr.eval 100 true (.place tk) none) stE 100000 == some
  "t.k: E has 2 constructors, and a field of a proof is read outside a match naming its constructor only in a type with exactly one (D153)"
#guard errOf (Ochr.eval 100 false (.place tk) none) stE 100000 == some
  "t.k: E has 2 constructors, and a field of a proof is read outside a match naming its constructor only in a type with exactly one (D153)"
#guard errOf (Ochr.readPlace 100 tk) stE 100000 == some
  "t.k: E has 2 constructors, and a field of a proof is read outside a match naming its constructor only in a type with exactly one (D153)"

/-- The library and `E`, as items. -/
def pfLib (_ : Unit) : List Item :=
  let p := Ochr.Test.libOf {} 2000000 PFRead ++ PFRead.decls
  p.filterMap fun d => (Ochr.Surface.resolveProgram p d).toOption

/-- The verdicts of definitions made by hand, checked in order after the library (`checkDefs`). -/
def pfVerdicts (ds : List Def) : List String :=
  let lib := pfLib ()
  ((checkDefs {} (lib ++ ds.map .defn)).drop lib.length).map fun (_, v, _) =>
    match v with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}"

/-- `def Bad : False := (let t = A; t.k)`, the core term of main's D153. -/
def badBody : Term := .letIn ⟨"t"⟩ (.ctor "E" 0 ⟨"A"⟩ [] []) (.place tk)
def falseTy : Term := .tind "False" []
def defBad : Def := { name := "Bad", hs := [], doms := [], cod := falseTy, body := badBody }

-- the whole program, after the library: rejected (it was accepted before main's D153)
#guard pfVerdicts [defBad] ==
  ["t.k: E has 2 constructors, and a field of a proof is read outside a match naming its constructor only in a type with exactly one (D153)"]

theorem stE_pos : ckVarPos stE.env 0 = some (.bind 0 0) := rfl
theorem stE_val : valAt stE.env (.bind 0 0) = .proof := rfl
theorem stE_find : stE.inds.find? (·.name == gK.ty) = some declE := rfl

/-- **The place-read step's hypothesis cannot hold at `t.k`** (D153), at every fuel, typed or untyped, from the stated
checker fact `PlaceInvD`; its reading half (`content`, `readPlace`, `placeType?`) PROVED. -/
theorem no_evalCore_tk (hPI : Master.PlaceInvD) {m b : Nat} {typed : Bool} {hint : Option Value} {v : Value}
    {T? : Option Value} {st' : MState} :
    ¬ Runs (Ochr.evalCore (m + 1) typed (.place tk) hint) stE b (v, T?) st' :=
  no_evalCore_proofField (ps := []) hPI stE_pos stE_val
    (fun f j bd hp hb => by
      rw [stE_pos] at hp; cases hp
      simp only [stE] at hb
      cases hb; rfl)
    stE_find rfl (by decide)

/-- **No read of `t.k` at any fuel** (no fact assumed). -/
theorem no_readPlace_tk {n b : Nat} {v : Value} {st' : MState} : ¬ Runs (Ochr.readPlace n tk) stE b v st' :=
  no_readPlace_proofField stE_pos stE_val stE_find (by decide)

/-! ## D153 (ii): a subsingleton's arm, as the typed check runs it (docs/31 D302) -/

-- both accepted
#guard ((Ochr.Test.runWith (some Prelude) "PFAnd" PFAnd {} (located := false)).allAsExpected)

/-- A body of the block, resolved after the library. -/
def bodyAnd (nm : String) : Term :=
  let p := Ochr.Test.libOf {} 2000000 PFAnd ++ PFAnd.decls
  match PFAnd.decls.find? (·.name == nm) with
  | some d => match Ochr.Surface.resolveProgram p d with
    | .ok (.defn df) => df.body
    | _ => .zero
  | none => .zero

/-- The one arm of a body that is a match, as the surface resolves it. -/
def armAnd (nm : String) : Term := match bodyAnd nm with
  | .matchInd _ _ [(_, a)] => a
  | _ => .zero

/-- The checker's state at the entry of a body with one parameter. -/
def entryAnd (nm : String) : Option MState :=
  let r := Ochr.Test.runWith (some Prelude) "PFAnd" PFAnd { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => (row.trace.toList.filterMap fun e => match e with
      | .state _ _ _ st => if st.env.size == 2 && st.env[1]!.binds.size == 2 then some st else none
      | _ => none).head?
  | none => none

/-- What the typed check runs for the arm (`bindDataFields` at `And(True, True)`'s constructor). -/
def boundArm (nm : String) (st : MState) : Option Term :=
  match st.inds.find? (·.name == "And") with
  | some d => match runMachine (Ochr.bindDataFields 1000 (.var 0) d [.tInd "True" [], .tInd "True" []] 0 (armAnd nm)) st
      100000 with
    | (.ok t _, _, _) => some t
    | _ => none
  | none => none

-- the original arms (what the untyped run and the reference run): `F` reads the field place `p.l`, `G` returns `5`
#guard match armAnd "F" with | .place (.field g (.var 0)) => g.ty == "And" && g.name == "l" | _ => false
#guard armAnd "G" == Term.ofNat 5
-- the typed check's arms: since main's D154 (in a match on a proof a field is a local of the arm only where it is not read as
-- a place) the arm as written, `p.l` and `5`, as the untyped run and the reference run it (D153 had let-bound both proof
-- fields to `⋆` and renamed the place to the local: `let l = (⋆ : True); let r = (⋆ : True); #1`)
#guard (entryAnd "F").any fun st => boundArm "F" st == some (armAnd "F")
#guard (entryAnd "G").any fun st => boundArm "G" st == some (armAnd "G")

end Ochr.Meaning.Steps.Form.ProofFieldRead
