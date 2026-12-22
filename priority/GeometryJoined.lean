import AffineAudit
import BandGraph
import BandConcentration
import DriveSampled
import ZoomTreeTail

/-!
# Geometric inputs for the triangle-shape proof

The diffuse graph argument is complete. A two-disk exclusion and a
uniform estimate on updates in rich distance classes are still needed.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."

namespace Erdos657.Finite
open Erdos657.Lower.LocalSites Algebra

theorem trdeg_from_islands (islands : Geometry.Bands.IslandGap) (C : ℕ) :
    ∃ k n₀ : ℕ, ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C * P.card →
      ∃ K : Subfield ℝ, trdeg ℚ K ≤ k ∧ ∃ S : Finset (K × K),
        Reduction.Proper S ∧ 7 * P.card ≤ 8 * S.card ∧
        (Shapes.distances S).card ≤ (Shapes.distances P).card :=
  Velocity.Flux.bounded_trdeg_core
    (Charts.regular_of_incidence Geometry.small_incidence (Geometry.Bands.graph_of_islands islands)) C

theorem minimum_from_geometry
    (islands : Geometry.Bands.IslandGap)
    (velocity : Velocity.Flux.SampledDecay) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_four Geometry.packing
    (Charts.regular_of_incidence Geometry.small_incidence (Geometry.Bands.graph_of_islands islands))
    (Velocity.Flux.velocity_of_sampled velocity) places

#print axioms trdeg_from_islands
#print axioms minimum_from_geometry
end Erdos657.Finite
