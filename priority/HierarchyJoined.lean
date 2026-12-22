import PartitionAudit
import ShellNested
import NestedCutsPlan
import ShellReduction
import VFlowExactShadow
import VFlowExactOffset
import IslandForceBinDetect

/-!
# The limit from finite partitions and arithmetic information on projections

Each of the last two implications has two explicit hypotheses.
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

theorem minimum_from_projections (islands : Geometry.Shells.NestedGap)
    (readings : Velocity.Flux.ProjectionRich) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  have charts := Charts.regular_of_incidence Geometry.small_incidence
    (Geometry.Bands.graph_of_islands (Geometry.Shells.islands_of_nested islands))
  have planar := Velocity.Flux.planar_of_projections Geometry.packing charts
    Arithmetic.square_uniformity (many_of_places places) readings
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence (Euclidean.of_cartesian planar)
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

theorem minimum_from_predictions (islands : Geometry.Shells.NestedGap)
    (agree : Velocity.Flux.PredictablePair) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  have charts := Charts.regular_of_incidence Geometry.small_incidence
    (Geometry.Bands.graph_of_islands (Geometry.Shells.islands_of_nested islands))
  have planar := Velocity.Flux.planar_of_predictable Geometry.packing charts
    Arithmetic.square_uniformity (many_of_places places) agree
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence (Euclidean.of_cartesian planar)
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

#print axioms minimum_from_projections
#print axioms minimum_from_predictions
end Erdos657.Finite
