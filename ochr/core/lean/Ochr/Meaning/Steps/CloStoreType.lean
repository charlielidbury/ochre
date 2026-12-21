import Ochr.Meaning.Steps.CloOwnType
import Ochr.Meaning.Steps.CloCallPlace
import Ochr.Meaning.DataModel.Exists.FrameLocal.Agree
import Ochr.Meaning.DataModel.Exists.FrameLocal.Run
import Ochr.Meaning.Conv.Hyps

/-!
# A closure stored at another type: are the two function types' meanings equal? (lead70; docs/31 D377)

Since RULING-69-FN (D376) a function's meaning carries its own telescope code, so the reference's strict test where
the checker stores a closure at a type that is not its own (an annotated `let f : T = λ…`, a closure returned through
a global's codomain, a closure passed at a parameter's type) is EQUALITY of the two function types' meanings
(`strict_clo_iff`, PROVED): the reference's run at such an accepted program succeeds exactly when the stored type
means the closure's own. This file computes the two meanings at the guarded programs (`CloCallPlace.lean`'s block
`CloAnn68`, `Scratch/CloStore70.lean`) and proves them equal from named facts; NO DIFFERENCE was found.

The facts about the model alone, PROVED here:
* `piTyAt_congrM`: a function type's meaning reads its domains and codomain only at tuples of MEMBER arguments
  (function extensionality over a telescope's later domains: two telescopes that agree there mean the same type);
* `ownTy_hints`: binder names reach a Π-type's meaning only through the sort decision;
* `run_call_global_congr`: a call through a global reads the global only through its meaning and its type's meaning;
* `run_fix_self`: a closure's meaning reads its own name only through the flags decision and the capture order.
-/

namespace Ochr.Meaning.Steps.Form.CloStore

open Classical
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form
open Ochr.Meaning.DataModel.Exists.FrameLocal (DomAgree CodAgree piTyAt_congr telStep telL_cons)

/-! ## Function extensionality over a telescope, at member arguments (model alone) -/

/-- Two telescope descriptions agree at every tuple of MEMBER arguments (each a member of its domain at the earlier
ones), and so do their codomains. -/
def TelAgreeM (R : DataRead) : List PiDom → List PiDom → PiCod → PiCod → List Sem → Prop
  | [], [], out, out', acc => out.isRef = out'.isRef ∧ out.cod acc = out'.cod acc
  | p :: ps, p' :: ps', out, out', acc => p.isRef = p'.isRef ∧ p.dom acc = p'.dom acc ∧
      ∀ a, a ∈ₛ[R] p.dom acc → TelAgreeM R ps ps' out out' (acc ++ [a])
  | _, _, _, _, _ => False

/-- A level's encoding of an element of a type's carrier is a member of the type. -/
def EncMem.{u} (L : Lvl.{u}) (R : DataRead) : Prop :=
  ∀ (T : TyM) (a : (L.codeOf T).1), L.enc (L.codeOf T).2 a ∈ₛ[R] T

theorem encMem_lvl0 (R : DataRead) : EncMem (lvl0 R) R := by
  intro T a
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩
  · exact ⟨a, rfl⟩
  · exact (a : PEmpty).elim
  · exact (a : PEmpty).elim

theorem encMem_lvl1 (R : DataRead) : EncMem (lvl1 R) R := by
  intro T a
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩
  · exact ⟨a.down, rfl⟩
  · exact ⟨a, rfl⟩
  · exact (a.down : PEmpty).elim

theorem encMem_lvl2 (R : DataRead) : EncMem (lvl2 R) R := by
  intro T a
  rcases T with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩
  · exact ⟨a.down.down, rfl⟩
  · exact ⟨a.down, rfl⟩
  · exact ⟨a, rfl⟩

section
universe u
variable (Lv : Lvl.{u})

/-- One parameter of a telescope code, from the rest at each element of its domain's carrier. -/
def telStepK (Fin : Type u) (r : Bool) (T : TyM)
    (k : (Lv.codeOf T).1 → (C : Type u) × Tel Lv.Code (extFin r Fin (Lv.codeOf T).1) C) :
    (C : Type u) × Tel Lv.Code Fin C :=
  ⟨(a : (Lv.codeOf T).1) → (k a).1, .param Fin r _ (Lv.codeOf T).2 _ fun a => (k a).2⟩

theorem telStep_eq_K (Fin : Type u) (r : Bool) (T : TyM) (H : (F : Type u) → Sem → (C : Type u) × Tel Lv.Code F C) :
    telStep Lv Fin r T H = telStepK Lv Fin r T (fun a => H (extFin r Fin (Lv.codeOf T).1) (Lv.enc (Lv.codeOf T).2 a)) :=
  rfl

/-- **The telescope code reads each domain and the codomain only at member arguments** (PROVED). -/
theorem telL_congrM (R : DataRead) (hm : EncMem Lv R) : ∀ (ds ds' : List PiDom) (acc : List Sem) (Fin : Type u)
    (out out' : PiCod), TelAgreeM R ds ds' out out' acc → telL Lv ds acc Fin out = telL Lv ds' acc Fin out'
  | [], [], acc, Fin, ⟨b, c⟩, ⟨b', c'⟩, ⟨hr, hc⟩ => by
    dsimp only at hr hc; subst hr
    cases b <;> (simp only [telL]; rw [hc])
  | p :: ps, p' :: ps', acc, Fin, out, out', ⟨hr, hd, hk⟩ => by
    rw [telL_cons, telL_cons, hr, hd, telStep_eq_K, telStep_eq_K]
    congr 1
    funext a
    exact telL_congrM R hm ps ps' _ _ out out' (hk _ (by rw [hd]; exact hm (p'.dom acc) a))
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

end

/-- `piProp` reads each domain and the body only at member arguments (PROVED). -/
theorem piProp_congrM (R : DataRead) : ∀ (ps ps' : List PiDom) (acc : List Sem) (out out' : PiCod),
    TelAgreeM R ps ps' out out' acc →
    piProp R ps acc (fun acc => if out.isRef then False else (out.cod acc).true) =
      piProp R ps' acc (fun acc => if out'.isRef then False else (out'.cod acc).true)
  | [], [], acc, out, out', ⟨hr, hc⟩ => by
    rw [propext (piProp_nil R acc _), propext (piProp_nil R acc _)]
    simp only [hr, hc]
  | p :: ps, p' :: ps', acc, out, out', ⟨_, hd, hk⟩ => by
    rw [propext (piProp_cons R p ps acc _), propext (piProp_cons R p' ps' acc _), hd]
    exact propext (forall_congr' fun a => imp_congr_right fun ha =>
      (piProp_congrM R ps ps' _ out out' (hk a (hd ▸ ha))).to_iff)
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

/-- **A function type's meaning reads its telescope only at member arguments** (PROVED; model alone): two telescopes
that agree at every tuple of member arguments mean the same type at every sort. -/
theorem piTyAt_congrM (R : DataRead) (l : Nat) (ps ps' : List PiDom) (out out' : PiCod)
    (h : TelAgreeM R ps ps' out out' []) : piTyAt R l ps out = piTyAt R l ps' out' := by
  match l with
  | 0 => simp only [piTyAt]; rw [piProp_congrM R ps ps' [] out out' h]
  | 1 => simp only [piTyAt]; rw [telL_congrM _ R (encMem_lvl0 R) ps ps' [] PUnit out out' h]
  | 2 => simp only [piTyAt]; rw [telL_congrM _ R (encMem_lvl1 R) ps ps' [] PUnit out out' h]
  | 3 => simp only [piTyAt]; rw [telL_congrM _ R (encMem_lvl2 R) ps ps' [] PUnit out out' h]
  | n + 4 => rfl

/-- Agreement everywhere (`DomAgree`/`CodAgree` at the right lengths) gives agreement at members. -/
theorem telAgreeM_of_agree (R : DataRead) : ∀ (ps ps' : List PiDom) (acc : List Sem) (out out' : PiCod),
    DomAgree acc.length ps ps' → CodAgree (acc.length + ps.length) out out' → TelAgreeM R ps ps' out out' acc
  | [], [], acc, out, out', _, hc => ⟨hc.1, hc.2 acc (by simp)⟩
  | p :: ps, p' :: ps', acc, out, out', h, hc => by
    obtain ⟨hr, hd⟩ := h.head
    exact ⟨hr, hd acc rfl, fun a _ => telAgreeM_of_agree R ps ps' _ out out' (by simpa using h.tail)
      ⟨hc.1, fun x hx => hc.2 x (by simp at hx ⊢; omega)⟩⟩
  | [], _ :: _, _, _, _, h, _ => absurd h.1 (by simp)
  | _ :: _, [], _, _, _, h, _ => absurd h.1 (by simp)

/-- The same telescope agrees with itself. -/
theorem telAgreeM_refl (R : DataRead) : ∀ (ps : List PiDom) (acc : List Sem) (out : PiCod),
    TelAgreeM R ps ps out out acc
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: ps, _, out => ⟨rfl, rfl, fun _ _ => telAgreeM_refl R ps _ out⟩

/-! ## The strict test at a storing site is equality of meanings -/

/-- **The strict test where a closure is stored at a type is EQUALITY of the two function types' meanings** (PROVED):
at a data sort, a closure that is not `err` is a member of a canonical type `T` iff `T` is its own function type. So
at an accepted program that stores a closure at a type not its own, the reference's run succeeds only if the stored
type MEANS the closure's own. -/
theorem strict_clo_iff (dm : DataModel) (l : Nat) (hl1 : 1 ≤ l) (hl3 : l ≤ 3) (φ : Future) (ds : List PiDom)
    (out : PiCod) (g : List Sem → Option BodyOut) (hne : closureAt dm.read l φ ds out g ≠ .err) (T : TyM)
    (hc : T.Canon) : closureAt dm.read l φ ds out g ∈ₛ[dm.read] T ↔ T = piTyAt dm.read l ds out := by
  have hown : closureAt dm.read l φ ds out g ∈ₛ[dm.read] piTyAt dm.read l ds out :=
    (closureAt_mem dm.read l (by omega) φ ds out g).resolve_right hne
  exact ⟨eq_of_closureAt_mem dm l hl1 φ ds out g hown T hc, fun h => h ▸ hown⟩

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **The λ's own function type** in the state `s` it is formed in: the `.fix` clause's `piT` (`fix_val_cases`), and
what the `.pi` clause gives a Π-term with the same binders, domains and codomain. -/
noncomputable def ownTy (s : SState) (hs : List Hint) (ds : List Term) (c : Term) : TyM :=
  piTyAt K.dm.read (K.D.piSort (scopeOf s) (.pi hs ds c)) (runDoms K ρ φ s ds)
    (codOf K ρ φ s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) c)

/-- **A Π-term annotation means `ownTy` of its own binders, domains and codomain** (PROVED; `run_pi_def`). -/
theorem run_pi_ownTy (tl : Bool) (hint : TyS) (s : SState) (hs : List Hint) (ds : List Term) (c : Term)
    (hok : PiOk K.dm.read (runDoms K ρ φ s ds) [] (codOf K ρ φ s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) c)) :
    runT K ρ φ tl hint (.pi hs ds c) s =
      some ((.ty (ownTy K ρ φ s hs ds c), .plain (TyM.univ (K.D.piSort (scopeOf s) (.pi hs ds c)))), s) := by
  rw [run_pi_def, if_pos hok]; rfl

/-- **Binder names reach a Π-type's meaning only through the sort decision** (PROVED): the domains and codomain are
read positionally (`runDoms`, `codOf` never read a hint). -/
theorem ownTy_hints (s : SState) (hs hs' : List Hint) (ds : List Term) (c : Term)
    (h : K.D.piSort (scopeOf s) (.pi hs ds c) = K.D.piSort (scopeOf s) (.pi hs' ds c)) :
    ownTy K ρ φ s hs ds c = ownTy K ρ φ s hs' ds c := by
  unfold ownTy; rw [h]

/-- **A call through a global reads the global only through its meaning and its type's meaning** (PROVED). -/
theorem run_call_global_congr (tl : Bool) (hint : TyS) (n n' : String) (args : List Term) (hd : Bool) (s : SState)
    (h1 : (K.C.global n).1 = (K.C.global n').1) (h2 : (K.C.global n).2.m = (K.C.global n').2.m)
    (hfl : K.D.flags (scopeOf s) (.call (.const n) args hd) = K.D.flags (scopeOf s) (.call (.const n') args hd))
    -- lead156: neither global is the function under check (the reference tests a constant head at the bound, lead155)
    (hc : K.cur.map (·.1) ≠ some n) (hc' : K.cur.map (·.1) ≠ some n') :
    runT K ρ φ tl hint (.call (.const n) args hd) s = runT K ρ φ tl hint (.call (.const n') args hd) s := by
  have hok : ∀ m, K.cur.map (·.1) ≠ some m → ∀ l, CurCallOk K (.const m) l := fun m hm _ x b hx hn => by
    have e : m = x := by simpa [Term.callsGfn] using hn
    subst e; exact absurd (by rw [hx]; rfl) hm
  have hcn := hok n hc
  have hcn' := hok n' hc'
  rw [runT]
  conv => rhs; rw [runT]
  rw [RunCtx.headRun_const_run, RunCtx.headRun_const_run]
  simp only [hcn, hcn', and_true]
  rw [hfl]
  generalize K.C.global n = fv at h1 h2 ⊢
  generalize K.C.global n' = fv' at h1 h2 ⊢
  obtain ⟨a, m, lb⟩ := fv
  obtain ⟨a', m', lb'⟩ := fv'
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- The capture order reads the term's free places, not its own name. -/
theorem capOrder_self (self self' : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) :
    capOrder (.fix self hs ds c dec body) = capOrder (.fix self' hs ds c dec body) := rfl

/-- **A closure's meaning reads its own name only through the flags decision** (PROVED): two `fix` terms that differ
only in the name of `self` run alike. -/
theorem run_fix_self (tl : Bool) (hint : TyS) (self self' : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (dec : Option Nat) (body : Term) (s : SState)
    (hfl : K.D.flags (scopeOf s) (.fix self hs ds c dec body) = K.D.flags (scopeOf s) (.fix self' hs ds c dec body)) :
    runT K ρ φ tl hint (.fix self hs ds c dec body) s = runT K ρ φ tl hint (.fix self' hs ds c dec body) s := by
  have hm : fixMoves K (.fix self hs ds c dec body) s = fixMoves K (.fix self' hs ds c dec body) s := rfl
  rw [run_fix_def, run_fix_def, hfl, capOrder_self self self', hm]

/-- **Two type functions with the same body mean the same function** (PROVED from the flags decision): a global's
meaning is its closure's (`GlobalsOk.fn`), and the closures of two `fix` terms that differ only in `self`'s name are
equal. -/
theorem meanV_clo_self (hint : TyS) (self self' : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (dec : Option Nat) (body : Term)
    (hfl : K.D.flags [] (.fix self hs ds c dec body) = K.D.flags [] (.fix self' hs ds c dec body)) :
    meanV K ρ φ hint (.clo [] (.fix self hs ds c dec body) []) = meanV K ρ φ hint (.clo [] (.fix self' hs ds c dec body) []) := by
  simp only [meanV]
  rw [run_fix_self K ρ φ false _ self self' hs ds c dec body _
    (by rw [show scopeOf (stateOf 0 (capsState (capsVals K ρ φ []) (capsTys K ρ φ []))) = [] from (by simp only [capsVals, capsTys]; rfl)]; exact hfl)]  -- REFOUND (lead99): the captures at [] by their equations

/-- **A codomain read through a type function: two globals that mean the same give the same function type**
(PROVED from the named equalities): the λ's own type with codomain `n(…)` and the annotation's with codomain
`n'(…)`, the same domains, given the sort decisions agree, the two globals' meanings and their types' meanings agree,
and the flags decision reads the two calls alike where the codomain is read. -/
theorem ownTy_cod_global (s : SState) (hs hs' : List Hint) (ds : List Term) (n n' : String) (args : List Term) (hd : Bool)
    (hsrt : K.D.piSort (scopeOf s) (.pi hs ds (.call (.const n) args hd)) =
      K.D.piSort (scopeOf s) (.pi hs' ds (.call (.const n') args hd)))
    (h1 : (K.C.global n).1 = (K.C.global n').1) (h2 : (K.C.global n).2.m = (K.C.global n').2.m)
    (hfl : ∀ acc : List Sem, acc.length = ds.length →
      K.D.flags (scopeOf (extendBy s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) acc)) (.call (.const n) args hd) =
      K.D.flags (scopeOf (extendBy s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) acc)) (.call (.const n') args hd))
    (hc : K.cur.map (·.1) ≠ some n) (hc' : K.cur.map (·.1) ≠ some n') :
    ownTy K ρ φ s hs ds (.call (.const n) args hd) = ownTy K ρ φ s hs' ds (.call (.const n') args hd) := by
  unfold ownTy
  rw [hsrt]
  have hlen : (runDoms K ρ φ s ds).length = ds.length := by
    simp only [runDoms]
    exact DataModel.Exists.FrameLocal.psOf_length _ _ (DataModel.Exists.FrameLocal.runBinds_length K ρ φ s _ ds [] [])
  refine piTyAt_congr _ _ _ _ _ _ (DomAgree.refl 0 _) ⟨rfl, fun acc ha => ?_⟩
  rw [codOf_data K ρ φ (fun _ h => by cases h), codOf_data K ρ φ (fun _ h => by cases h)]
  show (match run K ρ φ (.plain .err) _ _ with | some ((v, _), _) => v.asTy | none => TyM.err) =
    (match run K ρ φ (.plain .err) _ _ with | some ((v, _), _) => v.asTy | none => TyM.err)
  rw [run, run, run_call_global_congr K ρ φ false _ n n' args hd _ h1 h2 (hfl acc (by rw [ha, hlen])) hc hc']

/-- `Π(x : Nat). Nat` read in any state whose scope reads the parameter `other` (`N1`, `N2`, `N4`, `UseMk`, `E1`): its
meaning is fixed but for the sort decision. -/
theorem ownTy_natnat (s : SState) (hs : List Hint) (hpd : K.D.paramDecls (scopeOf s) [.nat] = [.other]) :
    ownTy K ρ φ s hs [.nat] .nat = piTyAt K.dm.read (K.D.piSort (scopeOf s) (.pi hs [.nat] .nat)) ColumnI.psI ColumnI.outI := by
  unfold ownTy; rw [ColumnI.runDoms_nat K ρ φ s hpd, ColumnI.codOf_nat]

/-- The empty frame a global's stored type value is read in (`meanV`'s `.tPi` clause at no capture). -/
noncomputable def s00 : SState := stateOf 0 (capsState (capsVals K ρ φ []) (capsTys K ρ φ []))

/-- **A defined type means its body's meaning** (PROVED from `GlobalsOk`): a global type constant whose stored value
is a Π-type value with no capture means that Π-term's own type read in the empty frame. -/
theorem const_pi_mean {st : MState} (hG : GlobalsOk K st) (n : String) (g : GDef)
    (hf : st.globals.find? (·.name == n) = some g) (hfn : g.fn? = none) (hs : List Hint) (ds : List Term) (c : Term)
    (hval : g.val = .tPi [] (.pi hs ds c) []) (hnp : ∀ P, (K.C.global n).2.m ≠ TyM.prop P)
    (hok : PiOk K.dm.read (runDoms K ρ φ (s00 K ρ φ) ds) []
      (codOf K ρ φ (s00 K ρ φ) (bindsOf K ρ φ (s00 K ρ φ) ds) (ds.map Term.isRefTy) c)) :
    (K.C.global n).1.asTy = ownTy K ρ φ (s00 K ρ φ) hs ds c := by
  rw [hG.const n g hf hfn ρ φ, hval]
  unfold constMean
  split
  · rename_i P h; exact absurd h (hnp P)
  · simp only [meanV]
    rw [if_pos (show CapsOk K.dm.read (capsVals K ρ φ []) (capsTys K ρ φ []) from by
      rw [capsVals, capsTys]; trivial)]
    rw [show runT K ρ φ false (.plain .err) (.pi hs ds c) (stateOf 0 (capsState (capsVals K ρ φ []) (capsTys K ρ φ []))) =
        _ from run_pi_ownTy K ρ φ false _ (s00 K ρ φ) hs ds c hok]
    rfl

/-- **`N2`: the defined type `FnT` and the λ's own type mean the same** (DERIVED from `GlobalsOk` and three decisions,
all satisfied at `N2`): `let f : FnT = (λ(x : Nat) : Nat => x)` stores the closure at `FnT`, whose value is
`Π(x : Nat). Nat`; its meaning is the closure's own type, given the two sort decisions agree (both `1`). -/
theorem n2_mean_eq {st : MState} (hG : GlobalsOk K st) (g : GDef) (hf : st.globals.find? (·.name == "FnT") = some g)
    (hfn : g.fn? = none) (hval : g.val = .tPi [] (.pi [⟨"x"⟩] [.nat] .nat) [])
    (hnp : ∀ P, (K.C.global "FnT").2.m ≠ TyM.prop P) (s : SState)
    (hpd0 : K.D.paramDecls [] [.nat] = [.other]) (hpd : K.D.paramDecls (scopeOf s) [.nat] = [.other])
    (hsrt : K.D.piSort [] (.pi [⟨"x"⟩] [.nat] .nat) = K.D.piSort (scopeOf s) (.pi [⟨"x"⟩] [.nat] .nat)) :
    (K.C.global "FnT").1.asTy = ownTy K ρ φ s [⟨"x"⟩] [.nat] .nat := by
  have hs0 : scopeOf (s00 K ρ φ) = [] := by unfold s00; simp only [capsVals, capsTys]; rfl  -- REFOUND (lead99)
  have hok : PiOk K.dm.read (runDoms K ρ φ (s00 K ρ φ) [.nat]) []
      (codOf K ρ φ (s00 K ρ φ) (bindsOf K ρ φ (s00 K ρ φ) [.nat]) ([Term.nat].map Term.isRefTy) .nat) := by
    rw [ColumnI.runDoms_nat K ρ φ _ (by rw [hs0]; exact hpd0), ColumnI.codOf_nat]; exact ⟨rfl, fun _ _ => rfl⟩
  rw [const_pi_mean K ρ φ hG "FnT" g hf hfn _ _ _ hval hnp hok, ownTy_natnat K ρ φ _ _ (by rw [hs0]; exact hpd0),
    ownTy_natnat K ρ φ s _ hpd, hs0, hsrt]

/-- **Two globals whose code differs only in its own name, at one stored type, mean alike** (DERIVED from `GlobalsOk`
and the flags decision): `TF` and `TG` (`def TF (n : Nat) : Type := Nat`, `TG` the same). -/
theorem globals_self_alike {st : MState} (hG : GlobalsOk K st) (n n' : String) (g g' : GDef) (self self' : Hint)
    (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term)
    (hf : st.globals.find? (·.name == n) = some g) (hf' : st.globals.find? (·.name == n') = some g')
    (ht : g.fn? = some (.fix self hs ds c dec body)) (ht' : g'.fn? = some (.fix self' hs ds c dec body))
    (hcur : (K.cur.map (·.1)) ≠ some n) (hcur' : (K.cur.map (·.1)) ≠ some n') (hty : g.ty = g'.ty)
    (hfl : K.D.flags [] (.fix self hs ds c dec body) = K.D.flags [] (.fix self' hs ds c dec body)) :
    (K.C.global n).1 = (K.C.global n').1 ∧ (K.C.global n).2.m = (K.C.global n').2.m :=
  ⟨by rw [(hG.fn n g _ hf ht hcur (fun _ => .err) noFuture).1, (hG.fn n' g' _ hf' ht' hcur' (fun _ => .err) noFuture).1]
      exact meanV_clo_self K (fun _ => .err) noFuture _ _ _ _ _ _ _ _ hfl,
   by rw [hG.ty n g hf hcur (fun _ => .err), hG.ty n' g' hf' hcur' (fun _ => .err), hty]⟩

/-- **`N3`: a codomain `TF(m)` against `TG(m)`** (DERIVED from `GlobalsOk` and decisions, all satisfied at `N3`):
`let f : (Π(m : Nat). TF(m)) = (λ(m : Nat) : TG(m) => m)` stores the closure at a type whose meaning is the closure's
own. -/
theorem n3_mean_eq {st : MState} (hG : GlobalsOk K st) (gF gG : GDef) (selfF selfG : Hint) (hsT : List Hint)
    (dsT : List Term) (cT : Term) (decT : Option Nat) (bodyT : Term)
    (hfF : st.globals.find? (·.name == "TF") = some gF) (hfG : st.globals.find? (·.name == "TG") = some gG)
    (htF : gF.fn? = some (.fix selfF hsT dsT cT decT bodyT)) (htG : gG.fn? = some (.fix selfG hsT dsT cT decT bodyT))
    (hcF : (K.cur.map (·.1)) ≠ some "TF") (hcG : (K.cur.map (·.1)) ≠ some "TG") (hty : gF.ty = gG.ty)
    (hflT : K.D.flags [] (.fix selfF hsT dsT cT decT bodyT) = K.D.flags [] (.fix selfG hsT dsT cT decT bodyT))
    (s : SState) (hs hs' : List Hint) (ds : List Term) (args : List Term) (hd : Bool)
    (hsrt : K.D.piSort (scopeOf s) (.pi hs ds (.call (.const "TF") args hd)) =
      K.D.piSort (scopeOf s) (.pi hs' ds (.call (.const "TG") args hd)))
    (hfl : ∀ acc : List Sem, acc.length = ds.length →
      K.D.flags (scopeOf (extendBy s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) acc)) (.call (.const "TF") args hd) =
      K.D.flags (scopeOf (extendBy s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) acc)) (.call (.const "TG") args hd)) :
    ownTy K ρ φ s hs ds (.call (.const "TF") args hd) = ownTy K ρ φ s hs' ds (.call (.const "TG") args hd) := by
  obtain ⟨h1, h2⟩ := globals_self_alike K hG "TF" "TG" gF gG selfF selfG hsT dsT cT decT bodyT hfF hfG htF htG hcF hcG
    hty hflT
  exact ownTy_cod_global K ρ φ s hs hs' ds "TF" "TG" args hd hsrt h1 h2 hfl hcF hcG

end

/-! ## Task 2: the head type at a call is canonical (`headOwn_of_mem`'s hypothesis)

`headOwn_of_mem` needs the head type `T` CANONICAL (no lifted code at the top: `.t1 _ (.lift ..)`, `.t2 _ (.lift ..)`).
A lifted code is never a function type's shape, so `callOf` at a lifted head type is `none` (`canon_of_callOf`): where
the reference's call succeeds (an unchecked call's entry condition; a checked call once `CallOfOkVG` gives it) the head
type is canonical. At a checked call through a place, `CallPtV.headTy` makes the head type the meaning of the checker's
stored type value; that value is a Π-type value of a `pi` term (the checker calls only through such a type), whose
meaning is canonical (`canon_meanV_tPi_pi`). Every type the model's function types produce is canonical
(`piTyAt_canon`). Combined: `headOwn_of_call`, `headOwn` with no canonicity hypothesis. -/

theorem err_canon : TyM.err.Canon := trivial

/-- **A function type's meaning is canonical**, at every sort (PROVED). -/
theorem piTyAt_canon (R : DataRead) (l : Nat) (ds : List PiDom) (out : PiCod) : (piTyAt R l ds out).Canon := by
  match l with
  | 0 => trivial
  | 1 => trivial
  | 2 => trivial
  | 3 => trivial
  | n + 4 => trivial

/-- **Where the reference's call succeeds, the head type is canonical** (PROVED): `callOf` answers only at a function
type's code at one of the three levels or at a proposition. -/
theorem canon_of_callOf (R : DataRead) (fv : Res) (as : List Res) (s : SState) (h : (callOf R fv as s).isSome) :
    fv.2.m.Canon := by
  obtain ⟨v, m, lb⟩ := fv
  dsimp only at h ⊢
  rcases m with ⟨A, c⟩ | ⟨A, c⟩ | ⟨A, c⟩
  · trivial
  · cases c with
    | lift => simp [callOf] at h
    | _ => trivial
  · cases c with
    | lift => simp [callOf] at h
    | _ => trivial

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **The meaning of a Π-type value of a `pi` term is canonical** (PROVED): its function type's meaning, or `err`. -/
theorem canon_meanV_tPi_pi (h : TyS) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term)
    (rd : List (DeclInfo × Value)) : (meanV K ρ φ h (.tPi cs (.pi hs ds c) rd)).asTy.Canon := by
  simp only [meanV]
  split
  · split
    · rename_i v R s' hr
      rw [run_pi_def] at hr
      split at hr
      · cases hr; exact piTyAt_canon K.dm.read _ _ _
      · cases hr
    · exact err_canon
  · exact err_canon

/-- **`headOwn` where the reference's call succeeds** (PROVED; no canonicity hypothesis): the head type of a call
whose `callOf` answers, holding a closure's meaning as a member, is the closure's own Π-type at its `capFrame`, or the
closure is the token. -/
theorem headOwn_of_call (ψ : Future) (hint : TyS) (cs : List Value) (self : Hint) (hs : List Hint) (ds : List Term)
    (c : Term) (dec : Option Nat) (body : Term) (rd : List (DeclInfo × Value)) (fvR : Res) (as : List Res) (s : SState)
    (hcall : (callOf K.dm.read fvR as s).isSome)
    (hm : meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) ∈ₛ[K.dm.read] fvR.2.m) :
    fvR.2.m = Master.piTC K ρ ψ cs rd hs ds c ∨ meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) = .proof :=
  headOwn_of_mem K ρ ψ hint cs self hs ds c dec body rd fvR.2.m (canon_of_callOf _ _ _ _ hcall) hm

/-- **`headOwn` at a checked call through a place** (PROVED from `headTy`'s equation): the head type is the meaning of
the checker's stored Π-type value. -/
theorem headOwn_of_headTy (ψ : Future) (hint : TyS) (cs : List Value) (self : Hint) (hs : List Hint) (ds : List Term)
    (c : Term) (dec : Option Nat) (body : Term) (rd : List (DeclInfo × Value)) (T : TyM) (h' : TyS) (cs' : List Value)
    (hs' : List Hint) (ds' : List Term) (c' : Term) (rd' : List (DeclInfo × Value))
    (hty : T = (meanV K ρ ψ h' (.tPi cs' (.pi hs' ds' c') rd')).asTy)
    (hm : meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) ∈ₛ[K.dm.read] T) :
    T = Master.piTC K ρ ψ cs rd hs ds c ∨ meanV K ρ ψ hint (.clo cs (.fix self hs ds c dec body) rd) = .proof :=
  headOwn_of_mem K ρ ψ hint cs self hs ds c dec body rd T (hty ▸ canon_meanV_tPi_pi K ρ ψ _ _ _ _ _ _) hm

end

/-! ## The checker's verdicts at the further storing sites (lead70; guarded)

The unit laws are conversion (D50: `And(True, P) ≡ P ≡ And(P, True)`): a parameter at `And(True, PT)` stored against
one at `PT` (`X2`, `X2b`) and a codomain `And(True, True)` against `True` (`X7`) are ACCEPTED; `And` at a type that is
not a proposition is REJECTED where it is written (`X1`, `X4`, `X5`, `X6`, `X8`), so the laws never identify a type
with a proposition. A borrow flag is never converted away (`X3`, rejected). A closure re-stored at a third type (`X9`),
a dependent telescope whose later domain reads an earlier parameter through a computed call (`G1`: `Bx(Add(m, Z))`
against `Bx(m)`; `G2` at the codomain), and a closure passed at a parameter whose codomain is another type function
(`E3`: `Ap`'s `TF(x)` against the λ's `TG(x)`) are ACCEPTED. -/
#guard_msgs (drop warning) in
ochr CloStore70 {
  def PT : Prop := Eq(Nat, Z, Z)
  def FnT : Type := (Π(x : Nat). Nat)
  reject def X1 (n : Nat) : Nat := (let f : (Π(x : And(True, Nat)). Nat) = (λ(x : Nat) : Nat => x); f(n))
  def X2 (n : Nat) : Nat := (let f : (Π(h : And(True, PT)). Nat) = (λ(h : PT) : Nat => Z); f(refl))
  def X2b (n : Nat) : Nat := (let f : (Π(h : PT). Nat) = (λ(h : And(PT, True)) : Nat => Z); f(refl))
  reject def X3 (n : Nat) : Nat := (let f : (Π(x : &Nat). Unit) = (λ(x : Nat) : Unit => ()); Z)
  reject def X4 : And(True, Nat) := Z
  reject def X5 (n : Nat) : Nat := (let f : (Π(x : Nat). And(True, Nat)) = (λ(x : Nat) : Nat => x); f(n))
  reject def X6 (n : Nat) : Nat := (let h : And(True, Nat) = n; h)
  def X7 : True := (let f : (Π(x : Nat). And(True, True)) = (λ(x : Nat) : True => I); f(Z))
  reject def X8 (n : Nat) : Nat := (let f : (Π(x : Nat). Nat) = (λ(x : And(Nat, True)) : Nat => x); f(n))
  def X9 (n : Nat) : Nat := (let f : FnT = (λ(x : Nat) : Nat => x); let g : (Π(y : Nat). Nat) = f; g(n))
  inductive Bx (n : Nat) := MkB(m : Nat)
  def Add (a : Nat) (b : Nat) : Nat by b := match b { Z => clone(a), S(k) => S(Add(clone(a), clone(k))), }
  def G1 (n : Nat) : Nat := (let f : (Π(m : Nat) (v : Bx(Add(m, Z))). Nat) = (λ(m : Nat) (v : Bx(m)) : Nat => m); f(n, MkB(Z)))
  def G2 (n : Nat) : Nat := (let f : (Π(m : Nat). Bx(Add(m, Z))) = (λ(m : Nat) : Bx(m) => MkB(Z)); let u = f(n); Z)
  def TF (n : Nat) : Type := Nat
  def TG (n : Nat) : Type := Nat
  def Ap (f : Π(x : Nat). TF(x)) (n : Nat) : Nat := f(n)
  def E3 (n : Nat) : Nat := Ap((λ(x : Nat) : TG(x) => x), n)
}

end Ochr.Meaning.Steps.Form.CloStore
