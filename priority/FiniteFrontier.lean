import Erdos657.Perturb
import Erdos657.Places
import EnergyBridge
import MixedPrior

/-!
# The independent argument after the finite inputs

Only the finite prefix of ThVerg's source is in this environment.
The three assumptions for the geometric reduction and the local input for
the shape lower bound are exposed individually.
-/
namespace Erdos657.Finite
open Erdos657.Core Erdos657.Derivative Erdos657.Lower Erdos657.Reduction

theorem many_of_places (localData : PlaceInput) : ManyShapes :=
  many_shapes_of_mixed mixed_input progression_energy (recovery_of_places localData)

theorem core_of_three (packing : Packing) (charts : RegularCharts)
    (velocity : Perturb.VelocityRigidity) : CoreReduction :=
  core_of_packing_and_separation packing (Perturb.separation_of_velocity charts velocity)

/-- The arithmetic theorem is proved on the Project 08 toolchain separately. -/
theorem remaining (packing : Packing) (charts : RegularCharts)
    (velocity : Perturb.VelocityRigidity) (localData : PlaceInput)
    (sextic : SquareUniformity) : PlanarDivergence :=
  conditional_planar (core_of_three packing charts velocity) sextic (many_of_places localData)

#check core_of_three
#check many_of_places
#check remaining
#print axioms mixed_input
#print axioms progression_energy
#print axioms core_of_three
#print axioms many_of_places
#print axioms remaining

end Erdos657.Finite
