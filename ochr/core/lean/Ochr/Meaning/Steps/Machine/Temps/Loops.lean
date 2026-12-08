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
