import Minimum
import CheckPrior

/-!
# Erdős–Davies 657 via ThVerg's earlier proof

The multiplier comes from the mathematical body of ThVerg's public submission
a54e93325ec039af055f540cb08535eec0e81702, prepared by prepare_check.py.
It does not come from the separate triangle-shape argument.
-/

namespace Minimum657

theorem erdos_davies_657 :
    Filter.Tendsto (fun n : ℕ => (D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_limit check_planar

#print axioms check_planar
#print axioms D_scalene
#print axioms attained
#print axioms D_le
#print axioms erdos_davies_657
#print erdos_davies_657
#print D
#print counts
#print Erdos657.Euclidean.Proper
#print Erdos657.Euclidean.distances

end Minimum657
