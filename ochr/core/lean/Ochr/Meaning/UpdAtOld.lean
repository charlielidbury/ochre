import Ochr.Obs
import Ochr.Meaning.OldEqnsAttr

/-!
# `Value.updAt` by its old equations (main 287ca07c)

`Value.updAt` is structural on the path since main's 287ca07c; before, it was well-founded on the
path and the value, with one equation per pattern (the marks `gloan` a step meets peeled by its
second equation). `Value.updAtWF` is the old definition word for word; `Value.updAt_eq_wf` proves
the two equal, and the old equations are restated of `Value.updAt` (each the old generated equation
with `Value.updAt` for `Value.updAtWF`), in the simp set `updAt_old`.
-/

namespace Ochr

/-- The definition of `Value.updAt` before main's 287ca07c (well-founded on the path and the value). -/
def Value.updAtWF (f : Value → Value) : List Step → Value → Option Value
  | [], v => some (f v)
  | ss, .gloan l w => (Value.updAtWF f ss w).map (.gloan l)
  | .deref :: ss, .borrow l w => (Value.updAtWF f ss w).map (.borrow l)
  | .proj 0 :: ss, .succ w => (Value.updAtWF f ss w).map .succ
  | .proj i :: ss, .ind t 0 h ps fs => match fs[i]? with
    | some v => (Value.updAtWF f ss v).map fun v' => .ind t 0 h ps (fs.set i v')
    | none => none
  | .field g :: ss, .ind t c h ps fs =>
    match (if t == g.ty && c == g.ctor then fs[g.idx]? else none) with
    | some v => (Value.updAtWF f ss v).map fun v' => .ind t c h ps (fs.set g.idx v')
    | none => none
  | _, _ => none

theorem Value.updAt_cons_eq_wf (f : Value → Value) (s : Step) (ss : List Step)
    (ih : ∀ v, Value.updAt f ss v = Value.updAtWF f ss v) (v : Value) :
    Value.updAt f (s :: ss) v = Value.updAtWF f (s :: ss) v := by
  cases v
  case gloan l w =>
    have := Value.updAt_cons_eq_wf f s ss ih w
    rw [Value.updAt.eq_2, Value.updUnderGloans.eq_1, ← Value.updAt.eq_2, this,
      Value.updAtWF.eq_2 _ _ _ _ (by simp)]
  all_goals rw [Value.updAt.eq_2, Value.updUnderGloans.eq_2 _ _ (by simp)]
  all_goals cases s
  all_goals simp [Value.updAtWF, ih]
  case succ.proj i => cases i <;> simp [Value.updAtWF]
  case ind.proj c _ _ _ i => cases c <;> simp [Value.updAtWF] <;> split <;> simp_all
  case ind.field => split <;> simp_all
termination_by sizeOf v

/-- **The structural `Value.updAt` is the old one.** -/
theorem Value.updAt_eq_wf (f : Value → Value) : ∀ (ss : List Step) (v : Value),
    Value.updAt f ss v = Value.updAtWF f ss v
  | [], v => by simp [Value.updAt, Value.updAtWF]
  | s :: ss, v => Value.updAt_cons_eq_wf f s ss (Value.updAt_eq_wf f ss) v

/-! The old equations, of `Value.updAt` (`Value.updAtWF.eq_1` to `eq_7`). -/

@[updAt_old] theorem Value.updAt_old_nil (f : Value → Value) (x : Value) :
    Value.updAt f [] x = some (f x) := by
  simp [Value.updAt_eq_wf, Value.updAtWF]

@[updAt_old] theorem Value.updAt_old_gloan (f : Value → Value) (x : List Step) (l : Nat) (w : Value)
    (h : x = [] → False) : Value.updAt f x (Value.gloan l w) = Option.map (Value.gloan l) (Value.updAt f x w) := by
  simp only [Value.updAt_eq_wf]; exact Value.updAtWF.eq_2 f x l w h

@[updAt_old] theorem Value.updAt_old_deref (f : Value → Value) (ss : List Step) (l : Nat) (w : Value) :
    Value.updAt f (Step.deref :: ss) (Value.borrow l w) = Option.map (Value.borrow l) (Value.updAt f ss w) := by
  simp only [Value.updAt_eq_wf]; exact Value.updAtWF.eq_3 f ss l w

@[updAt_old] theorem Value.updAt_old_succ (f : Value → Value) (ss : List Step) (w : Value) :
    Value.updAt f (Step.proj 0 :: ss) w.succ = Option.map Value.succ (Value.updAt f ss w) := by
  simp only [Value.updAt_eq_wf]; exact Value.updAtWF.eq_4 f ss w

@[updAt_old] theorem Value.updAt_old_proj (f : Value → Value) (i : Nat) (ss : List Step) (t : String) (h : Hint)
    (ps fs : List Value) :
    Value.updAt f (Step.proj i :: ss) (Value.ind t 0 h ps fs) =
      match fs[i]? with
      | some v => Option.map (fun v' => Value.ind t 0 h ps (fs.set i v')) (Value.updAt f ss v)
      | none => none := by
  simp only [Value.updAt_eq_wf]; exact Value.updAtWF.eq_5 f i ss t h ps fs

@[updAt_old] theorem Value.updAt_old_field (f : Value → Value) (g : FieldRef) (ss : List Step) (t : String) (c : Nat)
    (h : Hint) (ps fs : List Value) :
    Value.updAt f (Step.field g :: ss) (Value.ind t c h ps fs) =
      match if (t == g.ty && c == g.ctor) = true then fs[g.idx]? else none with
      | some v => Option.map (fun v' => Value.ind t c h ps (fs.set g.idx v')) (Value.updAt f ss v)
      | none => none := by
  simp only [Value.updAt_eq_wf]; exact Value.updAtWF.eq_6 f g ss t c h ps fs

@[updAt_old] theorem Value.updAt_old_other (f : Value → Value) (x : List Step) (x_1 : Value)
    (h1 : x = [] → False)
    (h2 : ∀ (l : Nat) (w : Value), x_1 = Value.gloan l w → False)
    (h3 : ∀ (ss : List Step) (l : Nat) (w : Value), x = Step.deref :: ss → x_1 = Value.borrow l w → False)
    (h4 : ∀ (ss : List Step) (w : Value), x = Step.proj 0 :: ss → x_1 = w.succ → False)
    (h5 : ∀ (i : Nat) (ss : List Step) (t : String) (h : Hint) (ps fs : List Value),
      x = Step.proj i :: ss → x_1 = Value.ind t 0 h ps fs → False)
    (h6 : ∀ (g : FieldRef) (ss : List Step) (t : String) (c : Nat) (h : Hint) (ps fs : List Value),
      x = Step.field g :: ss → x_1 = Value.ind t c h ps fs → False) :
    Value.updAt f x x_1 = none := by
  rw [Value.updAt_eq_wf]; exact Value.updAtWF.eq_7 f x x_1 h1 h2 h3 h4 h5 h6

end Ochr
