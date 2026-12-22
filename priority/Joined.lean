import FiniteFrontier
import Applied
import Minimum

/-!
# The manuscript route in a single Lean environment

Project 08 supplies the arithmetic theorem. The finite prefix of ThVerg's
source supplies only additive-combinatorics and incidence tools. The full
prior solution is outside this import graph.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "Checked the import boundary. The earlier planar theorem and its consequences are absent."

namespace Erdos657.Finite

open Erdos657.Core Erdos657.Derivative Erdos657.Lower Erdos657.Reduction

theorem planar_from_four (packing : Packing) (charts : RegularCharts)
    (velocity : Perturb.VelocityRigidity) (localData : PlaceInput) : PlanarDivergence :=
  remaining packing charts velocity localData Erdos657.Arithmetic.square_uniformity

theorem minimum_from_four (packing : Packing) (charts : RegularCharts)
    (velocity : Perturb.VelocityRigidity) (localData : PlaceInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence
    (Euclidean.of_cartesian (planar_from_four packing charts velocity localData))
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

#check Erdos657.Arithmetic.square_uniformity
#check core_of_three
#check many_of_places
#check planar_from_four
#check minimum_from_four
#print axioms Erdos657.Arithmetic.square_uniformity
#print axioms mixed_input
#print axioms progression_energy
#print axioms planar_from_four
#print axioms minimum_from_four

end Erdos657.Finite
