import ThreeJoined
import DigitFinish
import ClassUpgrade

/-!
# The local argument reduced to approximate descriptions of large digit classes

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

theorem minimum_from_near
    (graph : Charts.GraphExclusion)
    (stress : Velocity.StressGap)
    (digits : ApproxClassInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_three graph stress (regions_of_classes (classes_of_near digits))

#check classes_of_near
#print axioms classes_of_near
#check minimum_from_near
#print axioms minimum_from_near

end Erdos657.Finite
