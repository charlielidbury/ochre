import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Two simp sets: the old equations of `Value.updAt` and `firstLiveLoanOnPath`

Main's 287ca07c made the two functions structural (a step consumes a path's head; the `gloan` marks
a step meets are peeled by a helper, `Value.updUnderGloans`, `firstLiveGloan`), so the kernel can
compute through them. Their generated equations changed shape; about 230 proof sites on the proof
line unfolded them by the old shape (`simp [Value.updAt]`, `split` on the old match). The old
equations are proved of the new definitions (`UpdAtOld.lean`, `FlopOld.lean`) and gathered in these
two sets, so a site written `simp [Value.updAt]` reads `simp [updAt_old]` and is otherwise unchanged.
Registered here, apart from the lemmas, since a simp set is usable only in a module importing its
registration.
-/

/-- The old (well-founded) equations of `Value.updAt`, proved of the structural definition. -/
register_simp_attr updAt_old

/-- The old (well-founded) equations of `firstLiveLoanOnPath`, proved of the structural definition. -/
register_simp_attr flop_old
