import Mathlib
import ReplayTerms

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
#checkExport "../lean657/uniform/slice.bin"

#print axioms Arithmetic.CurveBounds.elimInProof_3
#print axioms Corollaries.RationalDistanceSets.hspanHconstCorollariesCurves
#print axioms Corollaries.RationalDistanceSets.algebraMapRatFunc_3
