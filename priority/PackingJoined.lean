import RichJoined
import RichPacking

/-!
# Packing reduced to a count of double failures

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

theorem minimum_from_failures
    (failures : Geometry.FewFailures)
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap)
    (regions : RegionInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_remaining (Geometry.residual_of_failures failures) graph stress regions

#check Geometry.sparse_tensor
#check Geometry.residual_of_failures
#print axioms Geometry.residual_of_failures
#check minimum_from_failures
#print axioms minimum_from_failures

end Erdos657.Finite
