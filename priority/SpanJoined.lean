import TwoJoined
import TubeReduce
import SpecFinish
import GridSupport

/-!
# A graph test on two cases and a velocity test on bounded-dimensional spans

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

theorem minimum_from_restricted
    (graph : Geometry.Tube.RestrictedExclusion)
    (vel : Velocity.Spec.SpanRigidity) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_four Geometry.packing
    (Charts.regular_of_incidence Geometry.small_incidence (Geometry.Tube.graph_of_restricted graph))
    (Velocity.Spec.velocity_of_span vel) places

#check Geometry.Tube.graph_of_restricted
#print axioms Geometry.Tube.graph_of_restricted
#check Velocity.Spec.velocity_of_span
#print axioms Velocity.Spec.velocity_of_span
#check minimum_from_restricted
#print axioms minimum_from_restricted

end Erdos657.Finite
