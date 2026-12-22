import RichJoined
import TensorTail

/-!
# Packing reduced to motions repeated in both orders

This variant uses the additional rich-motion bound Nr.Cr.Aq.rH.
It does not import the earlier solution's planar conclusion.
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

theorem minimum_from_tail
    (tail : Geometry.DoubleRich)
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap)
    (regions : RegionInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_four (Geometry.packing_of_tail tail)
    (Charts.regular_of_incidence Geometry.small_incidence graph)
    (Velocity.velocity_of_stress stress)
    (place_of_incidence (high_of_regions regions) Geometry.small_incidence)

#check Geometry.packing_of_tail
#print axioms Geometry.packing_of_tail
#check minimum_from_tail
#print axioms minimum_from_tail

end Erdos657.Finite
