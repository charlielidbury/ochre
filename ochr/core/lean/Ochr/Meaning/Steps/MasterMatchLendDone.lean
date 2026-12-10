import Ochr.Meaning.Steps.MasterMatchLendStep
import Ochr.Meaning.Steps.Machine.Temps.Quiet.JoinDischarge

/-!
# The lending path with the join's four checker facts discharged (lead92, RULING-92-2 (2))

`stepMatchSev_lend` (lead91) assumed four facts about the checker alone at the two segments of `joinEnds`' lending path:
`QuietMarkReservedG`, `QuietLendResultG`, `MarkKeepsG`, `LendKeepsG`. The other lane PROVED them (mc12,
`Steps/Machine/Temps/Quiet/JoinDischarge.lean`); here they are discharged by `exact`, and the step assumes the eight left.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **The lending path, DERIVED from eight named facts** (the join's four checker facts PROVED, mc12). -/
theorem stepMatchSev_lend8 (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hJM : JoinMarkG) (hRK : ReservedKeptG) (hJL : JoinLendG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean) (hRet : EvalRetLFG)
    {K : RunCtx} {φ : Future} (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = false →
      EvalSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
          ∃ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) = .ref x) :=
  stepMatchSev_lend hTag hST hEnt hJD hEK hJM hRK hJL quietMarkReservedG quietLendResultG markKeepsG lendKeepsG
    hTK hVC hcl hRet hc

end Ochr.Meaning.Steps.Form.Master
