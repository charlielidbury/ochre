import Ochr.Meaning.Steps.CallStartInv
import Ochr.Meaning.Steps.CallPtUnchecked

/-!
# The labels at an unchecked call are held at their parameters' content types: `ArgsHeldUG` restated and PROVED (lead70)

Handoff sixty-six, item 1. `ArgsHeldUG` as stated (`CallStep.lean`) is not provable: a labelled argument at a parameter
that is not a borrow is not covered by `BorrowArgsTyped`, and the round trip `toTy (codeOf T) = T` needs `T`
canonical. The restatement `ArgsHeldUR` takes the reference's call's success (an unchecked call's entry condition),
labels exactly at the borrow parameters (`CallPtLocalG`'s clause), and the borrow domains canonical at the arguments
(a slice of `CanonRule`; at sort `1` it holds outright, `RecDescR.canon_of_fit1`). `argsHeldUR` PROVES it.

The route: the reference's call walked the telescope code, decoding every argument (`callOfL_some`); along that walk
the borrow flags are the domains' (`telRefsL`) and the borrow content types are the domains' codes read back
(`telRefTysL`, `refTys_of_telCodL`), which is each domain itself (`Lvl.Fits.toTy_code`); `BorrowArgsTyped` holds each
borrow argument's label at that type; the in-place binder's type is the same domain (`psOf`); `callPre` keeps the
records.
-/

namespace Ochr.Meaning.Steps.Form.ArgsHeldU

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.CallInPlace
open Ochr.Meaning.Steps.Form.Master

universe u

/-! ## A list lemma: the borrow arguments, in order -/

theorem filter_zip_idx {α : Type _} : ∀ (xs : List α) (bs : List Bool) (j : Nat) (x : α), xs[j]? = some x →
    bs[j]? = some true → (((xs.zip bs).filter (·.2)).map (·.1))[((bs.take j).filter id).length]? = some x
  | x0 :: xs, b :: bs, 0, x, hx, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hb
    subst hx hb; simp
  | x0 :: xs, b :: bs, j + 1, x, hx, hb => by
    simp only [List.getElem?_cons_succ] at hx hb
    have ih := filter_zip_idx xs bs j x hx hb
    cases b <;> simpa using ih
  | [], _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, _, hb => by simp at hb

theorem take_map_filter_len {β : Type _} (ds : List β) (f : β → Bool) (j : Nat) :
    (((ds.map f).take j).filter id).length = ((ds.take j).filter f).length := by
  rw [← List.map_take, List.filter_map, List.length_map]; rfl

/-! ## Along a walk that decoded every argument -/

section
variable (L : Lvl.{u})

/-- **The borrow flags and the borrow content types a walk reads** (PROVED): along a walk of `telL`'s code that reached
a codomain, the flags are the domains', and the content type of each borrow parameter, at its index among the borrow
parameters, is its domain at the earlier arguments (where that domain is canonical). -/
theorem refTys_of_telCodL (hL : L.Lawful) {Fit : TyM → Prop} (hF : L.Fits Fit) (out : PiCod) :
    ∀ (ds : List PiDom) (acc : List Sem) (Fin : Type u) (args : List Sem) (bB : Bool × TyM),
      telCodL L (telL L ds acc Fin out).2 args = some bB →
      telRefsL L (telL L ds acc Fin out).2 args = ds.map (·.isRef) ∧
      ∀ (j : Nat) (d : PiDom), ds[j]? = some d → d.isRef = true → (d.dom (acc ++ args.take j)).Canon →
        (telRefTysL L (telL L ds acc Fin out).2 args)[((ds.take j).filter (·.isRef)).length]? =
          some (d.dom (acc ++ args.take j))
  | [], acc, Fin, args, bB, h => by
    rcases out with ⟨isRef, cod⟩
    cases args with
    | nil => cases isRef <;> exact ⟨by simp [telL, telRefsL], fun j d hd => by simp at hd⟩
    | cons a as => cases isRef <;> simp [telL, telCodL] at h
  | p :: ps, acc, Fin, [], bB, h => by simp [telL, telCodL] at h
  | p :: ps, acc, Fin, a :: as, bB, h => by
    rw [show (telL L (p :: ps) acc Fin out).2 = .param Fin p.isRef _ (L.codeOf (p.dom acc)).2 _ fun a =>
        (telL L ps (acc ++ [L.enc (L.codeOf (p.dom acc)).2 a]) (extFin p.isRef Fin (L.codeOf (p.dom acc)).1) out).2
        from rfl] at h ⊢
    erw [telCodL.eq_3] at h
    cases hx : L.dec (L.codeOf (p.dom acc)).2 a with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      dsimp only at h
      have hex : L.enc (L.codeOf (p.dom acc)).2 x = a := hL.enc_of_dec _ hx
      rw [hex] at h
      obtain ⟨ih1, ih2⟩ := refTys_of_telCodL hL hF out ps (acc ++ [a]) _ as bB h
      erw [telRefsL.eq_1, telRefTysL.eq_1]
      rw [hx]
      dsimp only
      rw [hex, ih1]
      refine ⟨rfl, fun j d hd hr hc => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
        subst hd
        simp only [hr, if_true, List.take_zero, List.filter_nil, List.length_nil, List.append_nil] at hc ⊢
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq]
        exact hF.toTy_code _ (hF.fit_of _ x) hc
      | succ j =>
        simp only [List.getElem?_cons_succ] at hd
        have e : acc ++ (a :: as).take (j + 1) = (acc ++ [a]) ++ as.take j := by simp
        rw [e] at hc ⊢
        have := ih2 j d hd hr hc
        cases hp : p.isRef
        · rw [hp] at this; simpa [List.take_succ_cons, List.filter_cons, hp] using this
        · rw [hp] at this; simpa [List.take_succ_cons, List.filter_cons, hp] using this

end

/-- **At one level: a borrow argument's label is held at its domain** (PROVED), given the walk, the strict test, and
the domain canonical. -/
theorem heldTy_of_walk (L : Lvl.{u}) (hL : L.Lawful) {Fit : TyM → Prop} (hF : L.Fits Fit) (R : DataRead)
    (ds : List PiDom) (out : PiCod) (fv : Res) (args : List Res) (s : SState) (bB : Bool × TyM)
    (hc : telCodL L (telL L ds [] PUnit out).2 (args.map (·.1)) = some bB)
    (hrefs : refsOf R fv.2.m (args.map (·.1)) = telRefsL L (telL L ds [] PUnit out).2 (args.map (·.1)))
    (hrt : refTysOf R fv.2.m (args.map (·.1)) = telRefTysL L (telL L ds [] PUnit out).2 (args.map (·.1)))
    (hbt : BorrowArgsTyped R fv args s) (j : Nat) (a : Res) (k : Nat) (d : PiDom) (ha : args[j]? = some a)
    (hk : a.2.label = some k) (hd : ds[j]? = some d) (hr : d.isRef = true)
    (hcan : (d.dom ((args.map (·.1)).take j)).Canon) : s.heldTy k = d.dom ((args.map (·.1)).take j) := by
  obtain ⟨h1, h2⟩ := refTys_of_telCodL L hL hF out ds [] PUnit _ bB hc
  have hb : (ds.map (·.isRef))[j]? = some true := by simp [hd, hr]
  have hz := filter_zip_idx args (ds.map (·.isRef)) j a ha hb
  rw [take_map_filter_len] at hz
  have hlab : (refLabelsOf R fv args)[((ds.take j).filter (·.isRef)).length]? = some (some k) := by
    simp only [refLabelsOf, hrefs, h1]
    rw [show (fun x : Res × Bool => x.1.2.label) = (fun r : Res => r.2.label) ∘ (fun x : Res × Bool => x.1) from rfl,
      ← List.map_map, List.getElem?_map, hz]
    simp [hk]
  obtain ⟨-, hty⟩ := hbt _ k hlab
  rw [hty, hrt]
  have := h2 j d hd hr (by simpa using hcan)
  simp only [List.nil_append] at this
  rw [List.getD_eq_getElem?_getD, this]
  rfl

theorem callPre_heldTy (c : Term) (args : List Res) (s : SState) : (callPre c args s).heldTy = s.heldTy := by
  unfold callPre; split <;> rfl

/-- **`ArgsHeldUG` RESTATED** (handoff sixty-six, item 1): at an accepted global's unchecked call whose reference call
succeeds, with labels exactly at the borrow parameters and the borrow domains canonical at the arguments, each
labelled argument is held at its parameter's binder type. -/
def ArgsHeldUR (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (stc : MState) (sc : SState) (asR : List Res) (gd : GDef)
    (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term),
    stc.globals.find? (·.name == g) = some gd → K.cur.map (·.1) ≠ some g → gd.fn? = some (.fix self hs ds c dec body) →
    GlobalsOk K stc → lG { K with Δ := Δ } hs ds c ≠ 0 →
    (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome →
    (∀ (i : Nat) (a : Res) (d : PiDom), asR[i]? = some a → (psG { K with Δ := Δ } ρ φ ds)[i]? = some d →
      a.2.label.isSome = d.isRef) →
    (∀ (i : Nat) (d : PiDom), (psG { K with Δ := Δ } ρ φ ds)[i]? = some d → d.isRef = true →
      (d.dom ((asR.map (·.1)).take i)).Canon) →
    ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc)

/-- **`ArgsHeldUR` PROVED** (nothing assumed). -/
theorem argsHeldUR (K : RunCtx) (φ : Future) : ArgsHeldUR K φ := by
  intro Δ ρ g stc sc asR gd self hs ds c dec body hfind hcur hfn hG hl0 hsucc hlab hcan
  have hbt := bat_of_refCall hsucc
  rw [refCall_eq_callOf hbt] at hsucc
  obtain ⟨⟨r, s'⟩, hx⟩ := Option.isSome_iff_exists.mp hsucc
  obtain ⟨-, hty, -⟩ := hG.accepted g gd self hs ds c dec body hfind hcur hfn Δ ρ φ
  have hdom := domMembers_of_callOf K.dm.read (lG { K with Δ := Δ } hs ds c) _ _ _ asR sc s' r hl0 hty hx
  intro j a k ha hk
  rw [callPre_heldTy]
  have hjl : j < (psG { K with Δ := Δ } ρ φ ds).length := by
    have := hdom.1; simp only [List.length_map] at this
    rw [← this]; exact (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨d, hd⟩ : ∃ d, (psG { K with Δ := Δ } ρ φ ds)[j]? = some d := ⟨_, List.getElem?_eq_getElem hjl⟩
  have hr : d.isRef = true := by have := hlab j a d ha hd; rw [hk] at this; simpa using this.symm
  obtain ⟨b, hb, hdd⟩ := psOf_get (bindsOf { K with Δ := Δ } ρ φ formG ds) ds j d hd
  have hlen : ((asR.take j).map (·.1)).length = j := by
    simp only [List.length_map, List.length_take]; have := (List.getElem?_eq_some_iff.1 ha).1; omega
  have hpb : (paramBind (fbG { K with Δ := Δ } ρ φ ds c).1 ((asR.take j).map (·.1)) a).ty.m =
      d.dom ((asR.map (·.1)).take j) := by
    simp only [paramBind, hlen]
    rw [show (fbG { K with Δ := Δ } ρ φ ds c).1 = bindsOf { K with Δ := Δ } ρ φ formG ds from rfl, hb, hdd,
      List.map_take]
  rw [hpb]
  have hc := hcan j d hd hr
  simp only [piTG] at hty
  generalize hl : lG { K with Δ := Δ } hs ds c = l at hty hl0
  unfold callOf at hx
  rw [hty] at hx
  match l, hl0 with
  | 1, _ =>
    change callOfL (lvl0 K.dm.read) _ _ _ _ = _ at hx
    obtain ⟨-, b, B, hw⟩ := Strict.callOfL_some (lvl0 K.dm.read) hx
    exact heldTy_of_walk (lvl0 K.dm.read) (lvl0_lawful _) (lvl0_fits _) K.dm.read _ _ _ asR sc (b, B) hw
      (by rw [hty]; rfl) (by rw [hty]; rfl) hbt j a k d ha hk hd hr hc
  | 2, _ =>
    change callOfL (lvl1 K.dm.read) _ _ _ _ = _ at hx
    obtain ⟨-, b, B, hw⟩ := Strict.callOfL_some (lvl1 K.dm.read) hx
    exact heldTy_of_walk (lvl1 K.dm.read) (lvl1_lawful _) (lvl1_fits _) K.dm.read _ _ _ asR sc (b, B) hw
      (by rw [hty]; rfl) (by rw [hty]; rfl) hbt j a k d ha hk hd hr hc
  | 3, _ =>
    change callOfL (lvl2 K.dm.read) _ _ _ _ = _ at hx
    obtain ⟨-, b, B, hw⟩ := Strict.callOfL_some (lvl2 K.dm.read) hx
    exact heldTy_of_walk (lvl2 K.dm.read) (lvl2_lawful _) (lvl2_fits _) K.dm.read _ _ _ asR sc (b, B) hw
      (by rw [hty]; rfl) (by rw [hty]; rfl) hbt j a k d ha hk hd hr hc
  | n + 4, _ => cases hx

/-- **The named fact left: an accepted global's borrow domains are canonical at member arguments** (MODEL; READ TRUE:
a borrow's content is in `Type₀` ([T-Ref] at the definition's typed check, D66), whose codes are level-0 and every
level-0 type is canonical; the run builds no lifted code at the top: the only lifts are inside `codeOf`, and
`toTy`/`of1`/`of2` read them back down). What `ArgsHeldUR` asks as (b), at the arguments the call decoded. -/
def BorrowDomsCanonG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (st : MState) (g : String) (gd : GDef) (self : Hint) (hs : List Hint)
    (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (args : List Sem),
    st.globals.find? (·.name == g) = some gd → K.cur.map (·.1) ≠ some g → gd.fn? = some (.fix self hs ds c dec body) →
    GlobalsOk K st → DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) args →
    ∀ (i : Nat) (d : PiDom), (psG { K with Δ := Δ } ρ φ ds)[i]? = some d → d.isRef = true → (d.dom (args.take i)).Canon

end Ochr.Meaning.Steps.Form.ArgsHeldU
