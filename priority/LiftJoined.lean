import ThreeJoined
import LiftFinish

/-!
# The local argument reduced to bounding the number of joint leading digits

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

theorem minimum_from_alphabet
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap)
    (digits : Geometry.Arrays.AlphabetInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_three graph stress (Geometry.Arrays.regions_of_alphabet digits)

#check Geometry.Arrays.regions_of_alphabet
#print axioms Geometry.Arrays.regions_of_alphabet
#check minimum_from_alphabet
#print axioms minimum_from_alphabet

end Erdos657.Finite
