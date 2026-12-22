import GeometryAudit
import ShellJoint
import ShellPair
import GeoTreeMotion
import GeoTreeDirections
import IslandForceTurn
import VFlowPins

/-!
# A second route through normalized distance ratios

Both the separated-disk and scalar degree hypotheses are explicit.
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

theorem minimum_from_ratios (islands : Geometry.Bands.IslandGap)
    (ratios : Velocity.Flux.RatioBound) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  have charts := Charts.regular_of_incidence Geometry.small_incidence
    (Geometry.Bands.graph_of_islands islands)
  have planar := Reduction.conditional_planar
    (Velocity.Flux.core_of_ratio Geometry.packing charts ratios)
    Arithmetic.square_uniformity (many_of_places places)
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence (Euclidean.of_cartesian planar)
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

theorem minimum_from_two_pins (islands : Geometry.Bands.IslandGap)
    (pins : Velocity.Flux.PinBound) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  have charts := Charts.regular_of_incidence Geometry.small_incidence
    (Geometry.Bands.graph_of_islands islands)
  have planar := Reduction.conditional_planar
    (Velocity.Flux.core_of_pins Geometry.packing charts pins)
    Arithmetic.square_uniformity (many_of_places places)
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence (Euclidean.of_cartesian planar)
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

#print axioms minimum_from_ratios
#print axioms minimum_from_two_pins
end Erdos657.Finite
