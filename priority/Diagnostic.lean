import PriorConsequences
import Applied

/-!
This statement audit uses the earlier solution for two implications with an
eventually impossible premise. It cannot be used to validate the independent
geometric arguments. This module is not imported by the triangle proof.
-/

namespace Minimum657.Scope
open Erdos657.Reduction

theorem all_statements_via_prior : CoreReduction ∧ SquareUniformity ∧ ManyShapes :=
  ⟨core_via_prior, Erdos657.Arithmetic.square_uniformity, many_via_prior⟩

#check all_statements_via_prior
#print axioms all_statements_via_prior
#print axioms core_via_prior
#print axioms Erdos657.Arithmetic.square_uniformity
#print axioms many_via_prior

end Minimum657.Scope
