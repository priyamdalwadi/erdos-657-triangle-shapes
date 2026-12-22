import Bridge
import Scope

/-!
These particular statements follow vacuously from ThVerg's theorem.
They are deliberately segregated from the independent formalization.
No theorem of the triangle-shape proof imports this module.
-/

namespace Minimum657.Scope
open Erdos657.Reduction

theorem core_via_prior : CoreReduction :=
  core_consequence (planar_of_limit erdos_davies_657)

theorem many_via_prior : ManyShapes :=
  shape_consequence (planar_of_limit erdos_davies_657)

#print axioms core_via_prior
#print axioms many_via_prior
#print axioms scope

end Minimum657.Scope
