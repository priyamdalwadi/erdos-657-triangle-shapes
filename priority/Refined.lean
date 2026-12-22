import Joined
import Erdos657.ChartsExtension
import Erdos657.VelocityStress
import Erdos657.Packing
import Erdos657.LocalSitesSparse
import Erdos657.LocalSitesRegions

/-!
# Refined sufficient estimates for the independent route

All estimates below are explicit propositions and remain hypotheses.
The imported proof of the original four-input reduction uses only a
finite prefix of the prior contribution alongside the arithmetic result.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."

namespace Erdos657.Finite
open Erdos657.Lower.LocalSites

theorem minimum_from_estimates
    (residual : Packing.ResidualBound)
    (incidence : SmallIncidence)
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap)
    (regions : RegionInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_four (Packing.packing_of_residual residual)
    (Charts.regular_of_incidence incidence graph)
    (Velocity.velocity_of_stress stress)
    (place_of_incidence (high_of_regions regions) incidence)

#check Packing.packing_of_residual
#check Charts.regular_of_incidence
#check Velocity.velocity_of_stress
#check high_of_regions
#check place_of_incidence
#check minimum_from_estimates
#print axioms minimum_from_estimates

end Erdos657.Finite
