import Ochr.Meaning.Steps.Machine.Temps.Hand

/-!
# The temporaries' fact: the loops that push one temporary per iteration (mc8)

`evalCall`'s arguments and `evalCtor`'s fields: each iteration evaluates one and holds it as a temporary, so the loop
adds its length to the top frame. Given to the walk first (`tin_go ih with tin_forIn_list_bump …`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {s₀ : MState} {F : List Nat}

/-- A loop each of whose iterations pushes one temporary and goes on. -/
theorem tin_forIn_list_bump {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b Q, TIn s₀ F Q F (bumpTop 1 Q) (body a b))
    (hy : ∀ a b, RetK (body a b) fun r => ∃ b', r = .yield b') (P : List Nat) :
    TIn s₀ F P F (bumpTop xs.length P) (forIn xs b body) := by
  induction xs generalizing b P with
  | nil => simpa using (tin_pure b : TIn s₀ F P F P (pure b : M β))
  | cons a as ih =>
    rw [List.forIn_cons]
    refine tin_bind_ret (hb a b P) (hy a b) fun r ⟨b', hr⟩ => ?_
    subst hr
    have := ih b' (bumpTop 1 P)
    have e : bumpTop as.length (bumpTop 1 P) = bumpTop (a :: as).length P := by
      rw [bumpTop_bumpTop, List.length_cons, Nat.add_comm]
    rw [e] at this; exact this

/-- `tin_forIn_list_bump` with the iterations' result read off the body by the walk (the yield as `RetK`). -/
theorem tin_forIn_list_bump' {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)} {P P' : List Nat}
    (hb : ∀ a b Q, TIn s₀ F Q F (bumpTop 1 Q) (body a b))
    (hy : ∀ a b, RetK (body a b) fun r => ∃ b', r = .yield b') (hP : P' = bumpTop xs.length P) :
    TIn s₀ F P F P' (forIn xs b body) := hP ▸ tin_forIn_list_bump xs b hb hy P

/-- A profile moved `n` times by `mv` (the per-iteration move of a loop). -/
def iterP (mv : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, P => P
  | n + 1, P => iterP mv n (mv P)

/-- **Any loop over a list** (mc9, the fix of mc8's hijack): each iteration moves the profile by the same function `mv`
of the profile it starts from, which the walk unifies from the body (`id` for a uniform body, `bumpTop 1` for a body
that pushes one temporary), so one lemma serves every loop of a function and none is hijacked. -/
theorem tin_forIn_list_mv {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    {mv : List Nat → List Nat} {P P' : List Nat}
    (hb : ∀ a b Q, TIn s₀ F Q F (mv Q) (body a b))
    (hy : ∀ a b, RetK (body a b) fun r => ∃ b', r = .yield b') (hP : P' = iterP mv xs.length P) :
    TIn s₀ F P F P' (forIn xs b body) := by
  subst hP
  induction xs generalizing b P with
  | nil => simp only [List.forIn_nil, List.length_nil, iterP]; exact tin_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    refine tin_bind_ret (hb a b P) (hy a b) fun r ⟨b', hr⟩ => ?_
    subst hr
    apply ih

@[simp] theorem iterate_fix (n : Nat) (P : List Nat) : iterP (fun Q : List Nat => Q) n P = P := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem iterate_id_list (n : Nat) (P : List Nat) : iterP (id : List Nat → List Nat) n P = P := iterate_fix n P

@[simp] theorem iterate_bumpTop (k n : Nat) (P : List Nat) : iterP (bumpTop k) n P = bumpTop (k * n) P := by
  induction n generalizing P with
  | zero => simp [iterP]
  | succ n ih =>
    show iterP (bumpTop k) n (bumpTop k P) = _
    rw [ih, bumpTop_bumpTop, Nat.mul_succ, Nat.add_comm]

@[simp] theorem iterate_bumpTop' (k n : Nat) (P : List Nat) : iterP (fun Q => bumpTop k Q) n P = bumpTop (k * n) P :=
  iterate_bumpTop k n P

/-- `subTop` cancels `bumpTop` with the count in either order (`bumpTop_bumpTop` merges `1 + n`). -/
@[simp] theorem subTop_bumpTop_one_add (n : Nat) (P : List Nat) : subTop (n + 1) (bumpTop (1 + n) P) = P := by
  rw [Nat.add_comm 1 n, subTop_bumpTop]

/-- `atLoc` at any anchors (the uniform `tin_atLoc` forced a profile-moving body, `callFn` in `evalCall`, to be
uniform: mc8's leftover `subTop (n + 1) X = X`). -/
theorem tin_atLoc_gen {α : Type} {P P' F' : List Nat} (l : Option Loc) {x : M α} (hx : TIn s₀ F P F' P' x) :
    TIn s₀ F P F' P' (atLoc l x) := by
  unfold atLoc
  split
  · exact hx
  · unfold locateErrors
    refine tin_tryCatchThe hx fun e => ?_
    split <;> exact tin_throwThe _

/-- An `if` whose branches see its condition (`tin_ite` forgets it: evalCtor's arity test `fields.length !=
as.length` must reach the closer of the loop's count). -/
theorem tin_ite_dep {α : Type} {c : Prop} [Decidable c] {x y : M α} {P P' F' : List Nat}
    (hx : c → TIn s₀ F P F' P' x) (hy : ¬ c → TIn s₀ F P F' P' y) : TIn s₀ F P F' P' (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

/-- The closer of the counting loops' leftovers: the loop's exit `iterP mv n P` at its count, the count read off the
arity test or `mapM`'s size, the cancellations, then the floor in context. -/
macro "len_close" : tactic => `(tactic| (
  (try simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at *)
  (try simp only [iterate_fix, iterate_bumpTop, iterate_bumpTop', Nat.one_mul, List.length_zipIdx, List.length_zip,
    Array.length_toList, List.size_toArray, bumpTop_bumpTop, *, Nat.min_self, subTop_bumpTop_one_add, subTop_bumpTop])
  (try assumption)))

theorem retK_mapM_list_length {α β : Type} (xs : List α) (f : α → M β) :
    RetK (xs.mapM f) (fun ys => ys.length = xs.length) := by
  induction xs with
  | nil => exact RetK.pure' rfl
  | cons a as ih =>
    rw [List.mapM_cons]
    exact RetK.bind' fun b => RetK.bind_of ih fun bs h => RetK.pure' (by simp [h])

theorem retK_mapM_array_size {α β : Type} (xs : Array α) (f : α → M β) :
    RetK (xs.mapM f) (fun ys => ys.size = xs.size) := by
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  exact RetK.bind_of (retK_mapM_list_length _ _) fun l h => RetK.pure' (by simp [h])

/-- An array mapped by a function of the uniform role: as many results as arguments. -/
theorem tin_mapM_array_size_bind {α β γ : Type} {P F' P' : List Nat} {xs : Array α} {f : α → M β}
    {k : Array β → M γ} (hf : ∀ a, TIn s₀ F P F P (f a)) (hk : ∀ ys, ys.size = xs.size → TIn s₀ F P F' P' (k ys)) :
    TIn s₀ F P F' P' (xs.mapM f >>= k) :=
  tin_bind_ret (tin_mapM_array xs hf) (retK_mapM_array_size xs f) hk

end Ochr.Meaning.Steps.Machine
