import ThreeJoined
import AtomFinish

/-!
# Two remaining inputs after proving packing and the local construction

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

theorem places : Lower.PlaceInput :=
  place_of_incidence (high_of_regions Geometry.Residues.regions) Geometry.small_incidence

theorem many_shapes : Reduction.ManyShapes := many_of_places places

theorem minimum_from_two
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_three graph stress Geometry.Residues.regions

#check Geometry.packing
#print axioms Geometry.packing
#check Geometry.Residues.regions
#print axioms Geometry.Residues.regions
#check places
#print axioms places
#check many_shapes
#print axioms many_shapes
#check minimum_from_two
#print axioms minimum_from_two

end Erdos657.Finite
