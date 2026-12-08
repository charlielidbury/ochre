import Ochr.Meaning.Steps.Machine.Clean.EvalCore4

/-!
# The evaluator's core by hand, fifth batch (mc7): `rewrite`

`rewrite h in u` runs erased (D169); its type is its hint (a clean optional type), or in a typed run the goal `G` it was
handed, after `u` is checked against the rewritten goal `rewriteGoal … G` (a clean TYPE: the role, `RewriteGoalCleanG`).
`J` is NOT here: see the handoff's section mc7 (its typed path's motive calls).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(5a) `rewrite h in u`** (and `rewriteR`). -/
theorem ecArm_rewrite (ih : MachineCleanIH nf) (h u : Term) : ECArm nf (.prim "rewrite" [h, u]) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(5a') `rewriteR`**, the same arm. -/
theorem ecArm_rewriteR (ih : MachineCleanIH nf) (h u : Term) : ECArm nf (.prim "rewriteR" [h, u]) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased

end Ochr.Meaning.Steps.Form.Master
