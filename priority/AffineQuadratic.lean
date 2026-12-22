import Erdos657.Core

/-!
# Recovering an orthonormal frame over one quadratic extension

Only one square root needs to be adjoined. The same extension works
for all the sites, irrespective of the number of sites.
-/

noncomputable section
namespace Erdos657.Affine
open Reduction Polynomial IntermediateField

theorem quadratic {K : Subfield ℝ} {b : ℕ} (bound : DegreeAtMost K b)
    {x : ℝ} (hx : x^2 ∈ K) :
    ∃ L : Subfield ℝ, K ≤ L ∧ x ∈ L ∧ DegreeAtMost L (b*2) := by
  let F := ↥K
  let a : K := ⟨x^2,hx⟩
  have hm := monic_X_pow_add_C (-a) (by decide : (2 : ℕ) ≠ 0)
  have he : aeval x (X^2+C (-a)) = 0 := by
    rw [map_add,map_pow,aeval_X,aeval_C,map_neg]
    exact add_neg_cancel _
  have hint : IsIntegral K x := ⟨_,hm,he⟩
  let L := F⟮x⟯
  have hdeg : Module.finrank K L ≤ 2 := by
    unfold L F
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.min K x hm he)).trans_eq natDegree_X_pow_add_C
  have : Module.Finite ℚ K := bound.1
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have h : Module.finrank ℚ L ≤ b*2 := by
    rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul bound.2 hdeg
  refine ⟨L.toSubfield,?_,IntermediateField.mem_adjoin_simple_self _ _,?_,?_⟩
  · intro t ht
    exact L.algebraMap_mem (⟨t,ht⟩ : K)
  · exact (inferInstance : Module.Finite ℚ L)
  · exact h

#print axioms quadratic
end Erdos657.Affine
