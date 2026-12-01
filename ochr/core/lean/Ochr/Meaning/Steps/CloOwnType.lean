import Ochr.Meaning.Steps.MasterCallPlace

/-!
# Membership pins a closure's own type (lead69; RULING-69-T1, RULING-69-FN; docs/31 D375, D376)

The question (RULING-68-T1's follow-up): the reference binds and passes a value only at a type it is a MEMBER of, and
`SGood` keeps every binding good at its type; does membership of a closure in a function type pin that type to the
closure's own, so that `CallPtV.headOwn` follows from goodness?

In the model as it was (D375) it did not: a function type's code encoded its elements by the CARRIER's tag alone
(`.el0 C f`), so membership was an equation of Lean types and pinned nothing of the telescope; the proved pair was
`Π(h : &E). Nat` against `Π(h : E). Nat` (`E` the empty proposition): different meanings, one carrier, every closure of
the first a member of the second (`clo_mem_other`, DELETED with the change below: true of the old model, false now).

RULING-69-FN (D376) made a function's meaning SELF-DESCRIBING, as a constructor value is (D59–D61): the element is
tagged with its own telescope code (`Sem.fn0 C t f`; `fn1`, `fn2` at the higher levels). Now:
* `closureAt_mem_iff` (PROVED): at a data sort, a closure that is not `err` is a member of `piTyAt R l' ds' out'` iff
  `l = l'` and the two telescope CODES are equal (`telL … = telL …`); `piTyAt_eq_of_mem`: then the two function types'
  meanings are equal.
* the pair above: the closure of the first is NOT a member of the second (`clo_not_mem_other`).
* at sort `0` a closure is `⋆` (`closureAt_zero`), a member of every true Π-proposition; there `callOf` returns the token
  whatever the head, so nothing is owed.
-/

namespace Ochr.Meaning

open Classical
open Ochr.Meaning.Steps.Form.Master (piTC lC psC outC capFrame)

/-- The two function types' telescope codes at sort `l` are equal (`True` off the data sorts). -/
def CodeEq (R : DataRead) (l : Nat) (ds : List PiDom) (out : PiCod) (ds' : List PiDom) (out' : PiCod) : Prop :=
  match l with
  | 1 => telL (lvl0 R) ds [] PUnit out = telL (lvl0 R) ds' [] PUnit out'
  | 2 => telL (lvl1 R) ds [] PUnit out = telL (lvl1 R) ds' [] PUnit out'
  | 3 => telL (lvl2 R) ds [] PUnit out = telL (lvl2 R) ds' [] PUnit out'
  | _ => True

/-- A closure at a level that is not `err` is the level's tag at its code. -/
theorem closureL_pack (L : Lvl) (φ : Future) {C : Type _} (t : Tel L.Code PUnit C) (g : List Sem → Option BodyOut)
    (h : closureL L φ t g ≠ .err) : ∃ F, closureL L φ t g = L.pack C t F := by
  unfold closureL at h ⊢
  split
  · exact ⟨_, rfl⟩
  · rename_i hn; rw [hn] at h; exact absurd rfl h

/-- Membership of a level-0 function in a function type at any sort: exactly sort `1` at the same code. -/
theorem fn0_mem_piTyAt (R : DataRead) (C : Type) (t : Tel Code0 PUnit C) (F : C) (l' : Nat) (ds' : List PiDom)
    (out' : PiCod) : (Sem.fn0 C t F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 1 ∧ telL (lvl0 R) ds' [] PUnit out' = ⟨C, t⟩ := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 =>
    simp only [piTyAt, piTyL, Sem.mem, true_and]
    generalize telL (lvl0 R) ds' [] PUnit out' = p
    obtain ⟨C', t'⟩ := p
    constructor
    · rintro ⟨a, ha⟩; injection ha with h1 h2 h3; subst h1; cases h2; rfl
    · intro h; cases h; exact ⟨F, rfl⟩
  | 2 => simp [piTyAt, piTyL, TyM.of1, Sem.mem, Code1.enc]
  | 3 => simp [piTyAt, piTyL, TyM.of2, Sem.mem, Code2.enc]
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- At level 1. -/
theorem fn1_mem_piTyAt (R : DataRead) (C : Type 1) (t : Tel Code1 PUnit C) (F : C) (l' : Nat) (ds' : List PiDom)
    (out' : PiCod) : (Sem.fn1 C t F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 2 ∧ telL (lvl1 R) ds' [] PUnit out' = ⟨C, t⟩ := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 => simp [piTyAt, piTyL, Sem.mem, Code0.enc]
  | 2 =>
    simp only [piTyAt, piTyL, TyM.of1, Sem.mem, true_and]
    generalize telL (lvl1 R) ds' [] PUnit out' = p
    obtain ⟨C', t'⟩ := p
    constructor
    · rintro ⟨a, ha⟩; injection ha with h1 h2 h3; subst h1; cases h2; rfl
    · intro h; cases h; exact ⟨F, rfl⟩
  | 3 => simp [piTyAt, piTyL, TyM.of2, Sem.mem, Code2.enc]
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- At level 2. -/
theorem fn2_mem_piTyAt (R : DataRead) (C : Type 2) (t : Tel Code2 PUnit C) (F : C) (l' : Nat) (ds' : List PiDom)
    (out' : PiCod) : (Sem.fn2 C t F ∈ₛ[R] piTyAt R l' ds' out') ↔ l' = 3 ∧ telL (lvl2 R) ds' [] PUnit out' = ⟨C, t⟩ := by
  match l' with
  | 0 => simp [piTyAt, TyM.prop, Sem.mem, Code0.enc]
  | 1 => simp [piTyAt, piTyL, Sem.mem, Code0.enc]
  | 2 => simp [piTyAt, piTyL, TyM.of1, Sem.mem, Code1.enc]
  | 3 =>
    simp only [piTyAt, piTyL, TyM.of2, Sem.mem, true_and]
    generalize telL (lvl2 R) ds' [] PUnit out' = p
    obtain ⟨C', t'⟩ := p
    constructor
    · rintro ⟨a, ha⟩; injection ha with h1 h2 h3; subst h1; cases h2; rfl
    · intro h; cases h; exact ⟨F, rfl⟩
  | n + 4 => simp only [piTyAt, TyM.err, Sem.mem]; exact ⟨fun ⟨a, _⟩ => a.elim, fun h => by omega⟩

/-- **Membership pins the sort and the CODE** (PROVED; RULING-69-FN): a closure at a data sort that is not `err` is a
member of a function type's meaning `piTyAt R l' ds' out'` iff the sorts are equal and the two telescope codes are equal.
(Before the change: iff the CARRIERS were equal, D375.) -/
theorem closureAt_mem_iff (R : DataRead) (l l' : Nat) (φ : Future) (ds : List PiDom) (out : PiCod)
    (ds' : List PiDom) (out' : PiCod) (g : List Sem → Option BodyOut) (hl : 1 ≤ l)
    (hne : closureAt R l φ ds out g ≠ .err) :
    (closureAt R l φ ds out g ∈ₛ[R] piTyAt R l' ds' out') ↔ l = l' ∧ CodeEq R l ds' out' ds out := by
  match l, hl, hne with
  | 1, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl0 R) φ _ g hne
    show closureL (lvl0 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF]
    exact (fn0_mem_piTyAt R _ _ F l' ds' out').trans ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | 2, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl1 R) φ _ g hne
    show closureL (lvl1 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF]
    exact (fn1_mem_piTyAt R _ _ F l' ds' out').trans ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | 3, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl2 R) φ _ g hne
    show closureL (lvl2 R) φ _ g ∈ₛ[R] _ ↔ _
    rw [hF]
    exact (fn2_mem_piTyAt R _ _ F l' ds' out').trans ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  | n + 4, _, hne => exact absurd rfl hne

/-- **Then the two function types' meanings are equal** (PROVED): what the frame property needs of a call's head type. -/
theorem piTyAt_eq_of_mem (R : DataRead) (l l' : Nat) (φ : Future) (ds : List PiDom) (out : PiCod)
    (ds' : List PiDom) (out' : PiCod) (g : List Sem → Option BodyOut) (hl : 1 ≤ l)
    (hne : closureAt R l φ ds out g ≠ .err) (hm : closureAt R l φ ds out g ∈ₛ[R] piTyAt R l' ds' out') :
    piTyAt R l' ds' out' = piTyAt R l ds out := by
  obtain ⟨rfl, h⟩ := (closureAt_mem_iff R l l' φ ds out ds' out' g hl hne).1 hm
  match l, hl, h with
  | 1, _, h => simp only [piTyAt, piTyL]; rw [h]
  | 2, _, h => simp only [piTyAt, piTyL]; rw [h]
  | 3, _, h => simp only [piTyAt, piTyL]; rw [h]
  | n + 4, _, _ => rfl

/-- At sort `0` a closure is the token `⋆`, whatever its domains and codomain. -/
theorem closureAt_zero (R : DataRead) (φ : Future) (ds : List PiDom) (out : PiCod) (g : List Sem → Option BodyOut) :
    closureAt R 0 φ ds out g = .proof := rfl

/-! ## The old model's pair, now separated

`clo_mem_other` (D375; DELETED by RULING-69-FN) said every closure of `Π(h : &E). Nat` is a member of `Π(h : E). Nat`
(`E` the empty proposition). It was true of the old model, whose encoding tagged a function by its carrier alone: the
two types have one carrier (functions out of `PLift False`, the codomain families equal by `funext`) and different
codes. It is false now: the encoding tags the code, and the codes differ (`piTy_ref_ne_val`), so `clo_not_mem_other`. -/

/-- One parameter: a borrow of the empty proposition. -/
def dsRefE : List PiDom := [⟨true, fun _ => TyM.prop False⟩]
/-- One parameter: the empty proposition, by value. -/
def dsValE : List PiDom := [⟨false, fun _ => TyM.prop False⟩]
/-- The codomain `Nat`. -/
def outNatE : PiCod := ⟨false, fun _ => TyM.nat⟩

/-- **Different meanings** (PROVED): the first parameter's borrow flag, read off each type's code, differs. -/
theorem piTy_ref_ne_val (R : DataRead) : piTyAt R 1 dsRefE outNatE ≠ piTyAt R 1 dsValE outNatE := by
  intro h
  have := congrArg (fun T => T.paramAt? R []) h
  simp [TyM.paramAt?, piTyAt, piTyL, telL, telParamL, dsRefE, dsValE] at this

/-- Every closure of the first type is built (its function is vacuous). -/
theorem clo_ref_ne_err (R : DataRead) (φ : Future) (g : List Sem → Option BodyOut) :
    closureAt R 1 φ dsRefE outNatE g ≠ .err := by
  show closureL (lvl0 R) φ _ g ≠ .err
  unfold closureL
  rw [show (telL (lvl0 R) dsRefE [] PUnit outNatE).2 = .param PUnit true (PLift False) (.prop False) _ _ from rfl]
  simp only [mkTelL]
  rw [dif_pos (fun x => x.down.elim)]
  simp

/-- **The closure of `Π(h : &E). Nat` is NOT a member of `Π(h : E). Nat`** (PROVED): membership pins the type. -/
theorem clo_not_mem_other (R : DataRead) (φ : Future) (g : List Sem → Option BodyOut) :
    ¬ closureAt R 1 φ dsRefE outNatE g ∈ₛ[R] piTyAt R 1 dsValE outNatE := fun hm =>
  piTy_ref_ne_val R (piTyAt_eq_of_mem R 1 1 φ dsRefE outNatE dsValE outNatE g (Nat.le_refl 1)
    (clo_ref_ne_err R φ g) hm).symm

/-! ## `headOwn` from the head's membership -/

/-- The data model reads an element as a constructor tree or a tagged element: never a function, never `err`. -/
theorem dmRead_cases (dm : DataModel) (d : IndDecl) (r : Rec) (A : Type) (a : A) :
    (dm.read.read d r A a = .el0 A a) ∨ ∃ n r' c fs, dm.read.read d r A a = .dat n r' c fs := by
  show (dm.readFn d r A a = _) ∨ ∃ n r' c fs, dm.readFn d r A a = _
  unfold DataModel.readFn
  split
  · right
    rename_i h
    obtain ⟨k, y, _⟩ := cast h a
    cases k with
    | zero => exact y.elim
    | succ k => exact ⟨_, _, _, _, rfl⟩
  · left; rfl

/-- A level-0 function is a member of a canonical type only at its own code. -/
theorem fn0_mem_canon (dm : DataModel) (C : Type) (t : Tel Code0 PUnit C) (F : C) (T : TyM) (hc : T.Canon)
    (hm : Sem.fn0 C t F ∈ₛ[dm.read] T) : T = .t0 C (.pi C t) := by
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩ <;> obtain ⟨a, ha⟩ := hm
  · cases c with
    | pi C' t' => injection ha with h1 h2 h3; subst h1; cases h2; rfl
    | data d r A =>
      rcases dmRead_cases dm d r A a with h | ⟨n, r', c, fs, h⟩ <;> (simp only [Code0.enc] at ha; rw [h] at ha; cases ha)
    | err => exact a.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha

/-- At level 1. -/
theorem fn1_mem_canon (dm : DataModel) (C : Type 1) (t : Tel Code1 PUnit C) (F : C) (T : TyM) (hc : T.Canon)
    (hm : Sem.fn1 C t F ∈ₛ[dm.read] T) : T = .t1 C (.pi C t) := by
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩ <;> obtain ⟨a, ha⟩ := hm
  · cases c with
    | data d r A =>
      rcases dmRead_cases dm d r A a with h | ⟨n, r', c, fs, h⟩ <;> (simp only [Code0.enc] at ha; rw [h] at ha; cases ha)
    | err => exact a.elim
    | _ => cases ha
  · cases c with
    | pi C' t' => injection ha with h1 h2 h3; subst h1; cases h2; rfl
    | lift => exact hc.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha

/-- At level 2. -/
theorem fn2_mem_canon (dm : DataModel) (C : Type 2) (t : Tel Code2 PUnit C) (F : C) (T : TyM) (hc : T.Canon)
    (hm : Sem.fn2 C t F ∈ₛ[dm.read] T) : T = .t2 C (.pi C t) := by
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩ <;> obtain ⟨a, ha⟩ := hm
  · cases c with
    | data d r A =>
      rcases dmRead_cases dm d r A a with h | ⟨n, r', c, fs, h⟩ <;> (simp only [Code0.enc] at ha; rw [h] at ha; cases ha)
    | err => exact a.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha
  · cases c with
    | pi C' t' => injection ha with h1 h2 h3; subst h1; cases h2; rfl
    | lift => exact hc.elim
    | _ => cases ha

/-- `err` is a member of no canonical type. -/
theorem err_not_mem_canon (dm : DataModel) (T : TyM) (hc : T.Canon) : ¬ Sem.err ∈ₛ[dm.read] T := by
  intro hm
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩ <;> obtain ⟨a, ha⟩ := hm
  · cases c with
    | data d r A =>
      rcases dmRead_cases dm d r A a with h | ⟨n, r', c, fs, h⟩ <;> (simp only [Code0.enc] at ha; rw [h] at ha; cases ha)
    | err => exact a.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha
  · cases c with
    | lift => exact hc.elim
    | _ => cases ha

/-- **A closure that is a member of its own function type is a member of a canonical type only if that type IS its own**
(PROVED; at a data sort). -/
theorem eq_of_closureAt_mem (dm : DataModel) (l : Nat) (hl : 1 ≤ l) (φ : Future) (ds : List PiDom) (out : PiCod)
    (g : List Sem → Option BodyOut) (hown : closureAt dm.read l φ ds out g ∈ₛ[dm.read] piTyAt dm.read l ds out)
    (T : TyM) (hc : T.Canon) (hm : closureAt dm.read l φ ds out g ∈ₛ[dm.read] T) : T = piTyAt dm.read l ds out := by
  have hne : closureAt dm.read l φ ds out g ≠ .err := fun h => by
    rw [h] at hown
    match l, hl with
    | 1, _ => exact err_not_mem_canon dm (piTyAt dm.read 1 ds out) (by simp [piTyAt, piTyL, TyM.of1, TyM.of2, TyM.Canon]) hown
    | 2, _ => exact err_not_mem_canon dm (piTyAt dm.read 2 ds out) (by simp [piTyAt, piTyL, TyM.of1, TyM.of2, TyM.Canon]) hown
    | 3, _ => exact err_not_mem_canon dm (piTyAt dm.read 3 ds out) (by simp [piTyAt, piTyL, TyM.of1, TyM.of2, TyM.Canon]) hown
    | n + 4, _ => obtain ⟨a, _⟩ := hown; exact a.elim
  match l, hl, hne with
  | 1, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl0 dm.read) φ _ g hne
    change closureL (lvl0 dm.read) φ _ g ∈ₛ[dm.read] T at hm
    rw [hF] at hm
    exact fn0_mem_canon dm _ _ F T hc hm
  | 2, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl1 dm.read) φ _ g hne
    change closureL (lvl1 dm.read) φ _ g ∈ₛ[dm.read] T at hm
    rw [hF] at hm
    exact fn1_mem_canon dm _ _ F T hc hm
  | 3, _, hne =>
    obtain ⟨F, hF⟩ := closureL_pack (lvl2 dm.read) φ _ g hne
    change closureL (lvl2 dm.read) φ _ g ∈ₛ[dm.read] T at hm
    rw [hF] at hm
    exact fn2_mem_canon dm _ _ F T hc hm
  | n + 4, _, hne => exact absurd rfl hne

/-- The `.fix` clause's shape, abstractly: an erased run gives the token, an unerased one the closure if it passed the
strict test. -/
theorem erased_strict_cases (Rd : DataRead) (fl : Bool × Bool) (cond : Prop) [Decidable cond] (w : Sem) (T : TyM)
    (t s s' : SState) (v : Sem) (R : TyS)
    (h : SM.erasedIf fl (fun _ => if cond then SM.strictS Rd (fun s' => some ((w, .plain T), s')) t else none) s =
      some ((v, R), s')) : v = .proof ∨ (v = w ∧ w ∈ₛ[Rd] T) := by
  unfold SM.erasedIf at h
  split at h
  · split at h
    · cases h; exact .inl rfl
    · cases h
    · cases h
  · unfold SM.stmtIf at h
    by_cases hc : cond
    · rw [if_pos hc] at h
      unfold SM.strictS at h
      dsimp only at h
      by_cases hm : w ∈ₛ[Rd] T
      · refine .inr ⟨?_, hm⟩
        rw [if_pos (show w ∈ₛ[Rd] (TyS.plain T).m from hm)] at h
        split at h
        · simp only [Option.map_some, Option.some.injEq] at h; exact (congrArg (fun p => p.1.1) h).symm
        · simp only [Option.some.injEq] at h; exact (congrArg (fun p => p.1.1) h).symm
      · rw [if_neg (show ¬ w ∈ₛ[Rd] (TyS.plain T).m from hm)] at h
        split at h <;> simp at h
    · rw [if_neg hc] at h
      split at h <;> simp at h

/-- **What the `.fix` clause returns** (PROVED): the token, or the closure at the clause's own sort, domains and codomain,
a member of its own function type. -/
theorem fix_val_cases (K : RunCtx) (ρ : Assignment) (ψ : Future) (tl : Bool) (hint : TyS) (self : Hint) (hs : List Hint)
    (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (s : SState) (v : Sem) (R : TyS) (s' : SState)
    (h : runT K ρ ψ tl hint (.fix self hs ds c dec body) s = some ((v, R), s')) :
    v = .proof ∨ ∃ g, v = closureAt K.dm.read (K.D.piSort (scopeOf s) (.pi hs ds c)) ψ (runDoms K ρ ψ s ds)
        (codOf K ρ ψ s (bindsOf K ρ ψ s ds) (ds.map Term.isRefTy) c) g ∧
      v ∈ₛ[K.dm.read] piTyAt K.dm.read (K.D.piSort (scopeOf s) (.pi hs ds c)) (runDoms K ρ ψ s ds)
        (codOf K ρ ψ s (bindsOf K ρ ψ s ds) (ds.map Term.isRefTy) c) := by
  rw [run_fix_def] at h
  rcases erased_strict_cases _ _ _ _ _ _ _ _ _ _ h with hp | ⟨hv, hm⟩
  · exact .inl hp
  · exact .inr ⟨_, hv, hv ▸ hm⟩

/-- **`headOwn` FROM THE HEAD'S MEMBERSHIP** (PROVED; RULING-69-FN): if a closure value's meaning is a member of a
canonical type `T` (the reference's head type at a call: `CallPtV.headMem`), then `T` IS the closure's own Π-type read at
its `capFrame`, at the future the meaning is read at — or the closure is the token (sort `0`, or an erased formation),
where `callOf` returns the token whatever the head's proposition. No relation clause, no conversion. -/
theorem headOwn_of_mem (K : RunCtx) (ρ : Assignment) (ψ : Future) (hint : TyS) (cs : List Value) (self : Hint)
    (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (rd : List (DeclInfo × Value))
    (T : TyM) (hc : T.Canon)
    (hm : meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) ∈ₛ[K.dm.read] T) :
    T = piTC K ρ ψ cs rd hs ds c ∨ meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) = .proof := by
  generalize hv : meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) = v at hm ⊢
  simp only [meanV] at hv
  split at hv
  · split at hv
    · rename_i v' R s' hr
      subst hv
      rcases fix_val_cases K ρ ψ false _ self hs ds c dec body _ v' R s' hr with hp | ⟨g, hv, hown⟩
      · exact .inr hp
      · subst hv
        generalize hl : K.D.piSort _ _ = l at hown hm ⊢
        match l, hl with
        | 0, _ => exact .inr (closureAt_zero _ _ _ _ _)
        | l + 1, hl =>
          refine .inl ?_
          have := eq_of_closureAt_mem K.dm (l + 1) (Nat.succ_pos l) ψ _ _ g hown T hc hm
          rw [this]
          simp only [piTC, lC, psC, outC, capFrame]
          rw [hl]
    · subst hv; exact absurd hm (err_not_mem_canon K.dm T hc)
  · subst hv; exact absurd hm (err_not_mem_canon K.dm T hc)

end Ochr.Meaning
