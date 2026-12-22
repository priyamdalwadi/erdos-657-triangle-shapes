import SpecFrame

/-!
# Second moments inside a comparison class
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ J : Type*} {U : Finset ι} {I : Finset J} {d : ι → ι → Λ}
  {X W : ι → Vec} {V : J → ι → Vec} {R κ τ : ℝ}


theorem class_variance (S : Finset ι) (f : ι → ℂ)
    (h : ∀ p ∈ S, ∀ q ∈ S, ‖f p - f q‖ ≤ τ) :
    (S.card : ℝ) * ∑ p ∈ S, ‖f p‖^2 ≤
      ‖∑ p ∈ S, f p‖^2 + (S.card : ℝ)^2 * τ^2 / 2 := by
  have dist (p q : ι) :
      ‖f p‖^2 + ‖f q‖^2 - 2 * (f p * conj (f q)).re = ‖f p - f q‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_sub]
  have t : (∑ p ∈ S, ∑ q ∈ S, (‖f p‖^2 + ‖f q‖^2 - 2 * (f p * conj (f q)).re)) ≤
      ∑ _p ∈ S, ∑ _q ∈ S, τ^2 :=
    sum_le_sum fun p hp => sum_le_sum fun q hq =>
      (dist p q).le.trans (pow_le_pow_left₀ (norm_nonneg _) (h p hp q hq) _)
  have e : (∑ p ∈ S, ∑ q ∈ S, (f p * conj (f q)).re) = ‖∑ p ∈ S, f p‖^2 := by
    simp only [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum,
      Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,e] at t
  linarith only [t]

theorem class_defect (hd : Defect U d X W τ) (r : Λ) :
    ((fiber U d r).card : ℝ) * (∑ p ∈ fiber U d r, ‖variation X W p.1 p.2‖^2) ≤
      ‖∑ p ∈ fiber U d r, variation X W p.1 p.2‖^2 + ((fiber U d r).card : ℝ)^2 * τ^2 / 2 := by
  apply class_variance
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hz,hw⟩ := mem_product.mp hq
  exact hd _ hx _ hy _ hz _ hw (ep.trans eq.symm)

#print axioms class_defect

end Erdos657.Velocity
