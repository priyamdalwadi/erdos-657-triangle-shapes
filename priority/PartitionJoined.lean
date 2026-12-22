import RefinementAudit
import ShellPartition
import GeoTreeDisplay
import GeoTreeChoice
import VFlowOrbit

/-!
# Conditional bounds using individual degrees on a positive fraction of edges

The edges may belong to different fields. Their abundance in an arbitrary
counterexample is still a hypothesis.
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

theorem minimum_from_dense_degrees (islands : Geometry.Bands.IslandGap)
    (dense : Velocity.Flux.DenseDegree) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  have charts := Charts.regular_of_incidence Geometry.small_incidence
    (Geometry.Bands.graph_of_islands islands)
  have planar := Velocity.Flux.planar_of_dense Geometry.packing charts
    Arithmetic.square_uniformity (many_of_places places) dense
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence (Euclidean.of_cartesian planar)
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

theorem minimum_from_one_pivot (islands : Geometry.Bands.IslandGap)
    (pivot : Velocity.Flux.PivotBound) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_dense_degrees islands (Velocity.Flux.dense_of_pivot pivot)

#print axioms minimum_from_dense_degrees
#print axioms minimum_from_one_pivot
end Erdos657.Finite
