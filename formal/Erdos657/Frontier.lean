import Erdos657.Bins
import Erdos657.Derivative
import Erdos657.Growth
import Erdos657.Lines
import Erdos657.Recovery

/-!
# Dependency boundary of the triangle proof

Each hypothesis is an explicit proposition. The arithmetic and progression
results use different external sources, which are kept in separate modules.
-/
namespace Erdos657.Frontier

open Reduction Core Derivative Lower

theorem core (pack : Packing) (charts : RegularCharts) (rigid : ApproximateRigidity) :
    CoreReduction :=
  core_of_packing_and_separation pack (separation_of_rigidity charts rigid)

theorem shapes (mixed : MixedInput) (growth : DifferenceGrowth) (records : RecordInput) :
    ManyShapes :=
  many_shapes_of_mixed mixed (progression_of_growth growth) (recovery_of_records records)

theorem planar (pack : Packing) (charts : RegularCharts) (rigid : ApproximateRigidity)
    (arithmetic : SquareUniformity) (mixed : MixedInput) (growth : DifferenceGrowth)
    (records : RecordInput) : PlanarDivergence :=
  conditional_planar (core pack charts rigid) arithmetic (shapes mixed growth records)

end Erdos657.Frontier
