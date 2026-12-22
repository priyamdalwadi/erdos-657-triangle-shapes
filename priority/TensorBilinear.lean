import Erdos657.Packing
import TensorMass

/-!
# Bilinear discrepancy tests for the residual tensor

A test whose second factor is fixed in the column index gains a square
root of the Gram mass. A constant second factor gives exact cancellation
on centered columns. The sum of the tensors is bounded by passing to
mixed Gram matrices with a conjugated second column family.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {ι J : Type} {U : Finset ι} {I : Finset J}
  {u v f : J → ι → ℂ} {g : ι → ℂ} {R ε : ℝ}

theorem bil_tensor (U : Finset ι) (f g u v : ι → ℂ) :
    bil U f g (tensor u v) =
      dot U f u * dot U g v + dot U f v * dot U g u := by
  simp only [bil, tensor, dot, map_add, map_mul, sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_sum_bound (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hg : ∀ x ∈ U, ‖g x‖ ≤ R)
    (hm : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2) :
    (∑ i ∈ I, ‖dot U g (u i)‖) ≤ R * Real.sqrt ε * I.card * U.card := by
  have hb : ∀ x ∈ U, ‖conj (g x)‖ ≤ R := by
    intro x hx
    rw [Complex.norm_conj]
    exact hg x hx
  have hd (i : J) : ‖dot U g (u i)‖ = ‖test U (fun x => conj (g x)) (u i)‖ := by
    rw [dot_flip U (u i) g, Complex.norm_conj]
    simp only [dot, test, mul_comm]
  simp_rw [hd]
  have ht := (test_bound I u U (fun x => conj (g x)) hb).trans
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have cs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
    (fun i => ‖test U (fun x => conj (g x)) (u i)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  apply le_of_sq_le_sq _ (by positivity)
  refine (cs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt he]
  ring

private theorem dot_uniform {f u : ι → ℂ}
    (hf : ∀ x ∈ U, ‖f x‖ ≤ 2 * R)
    (hu : ∀ x ∈ U, ‖u x‖ ≤ 2 * R) :
    ‖dot U f u‖ ≤ 4 * R ^ 2 * U.card := by
  rw [dot, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hf x hx) (hu x hx) (norm_nonneg _)
    ((norm_nonneg _).trans (hf x hx))).trans_eq (by ring)

theorem bil_tensor_bound (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ 2 * R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ 2 * R)
    (hmu : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (hmv : mass U I v ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (hf : ∀ i ∈ I, ∀ x ∈ U, ‖f i x‖ ≤ 2 * R)
    (hg : ∀ x ∈ U, ‖g x‖ ≤ R) :
    (∑ i ∈ I, ‖bil U (f i) g (tensor (u i) (v i))‖) ≤
      8 * R ^ 3 * Real.sqrt ε * I.card * (U.card : ℝ) ^ 2 := by
  have h (i : J) (hi : i ∈ I) :
      ‖bil U (f i) g (tensor (u i) (v i))‖ ≤
        4 * R ^ 2 * U.card * (‖dot U g (v i)‖ + ‖dot U g (u i)‖) := by
    rw [bil_tensor, mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (dot_uniform (hf i hi) (hu i hi)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (dot_uniform (hf i hi) (hv i hi)) (norm_nonneg _))
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (dot_sum_bound hR he hg hmv)
    (dot_sum_bound hR he hg hmu)) (by positivity)).trans_eq (by ring)

theorem bil_tensor_zero (hu : ∀ i ∈ I, ∑ x ∈ U, u i x = 0)
    (hv : ∀ i ∈ I, ∑ x ∈ U, v i x = 0) (f : J → ι → ℂ) :
    (∑ i ∈ I, ‖bil U (f i) (fun _ => 1) (tensor (u i) (v i))‖) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  simp only [bil_tensor, dot, one_mul, ← map_sum, hu i hi, hv i hi, map_zero, mul_zero,
    add_zero, norm_zero]

private theorem mixed_energy (he : 0 ≤ ε)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ 2 * R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ 2 * R)
    (hmu : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (hmv : mass U I v ≤ ε * I.card * (U.card : ℝ) ^ 2) :
    (∑ x ∈ U, ∑ y ∈ U, ‖∑ i ∈ I, u i x * v i y‖ ^ 2) ≤
      4 * R ^ 2 * ε * (I.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by
  let w : J → ι → ℂ := fun i y => conj (v i y)
  have hw : ∀ i ∈ I, ∀ y ∈ U, ‖w i y‖ ≤ 2 * R := by
    simpa only [w, Complex.norm_conj] using hv
  have hmw : mass U I w ≤ ε * I.card * (U.card : ℝ) ^ 2 :=
    (mass_conjugate U I v).trans_le hmv
  have h₁ := (gram_sq_bound hu).trans (mul_le_mul_of_nonneg_left hmu (by positivity))
  have h₂ := (gram_sq_bound hw).trans (mul_le_mul_of_nonneg_left hmw (by positivity))
  have h := crossGram_cauchy U U I u w
  simp only [crossGram, w, starRingEnd_self_apply] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))).trans_eq ?_
  ring

theorem tensor_mean (he : 0 ≤ ε)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ 2 * R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ 2 * R)
    (hmu : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (hmv : mass U I v ≤ ε * I.card * (U.card : ℝ) ^ 2) :
    (∑ x ∈ U, ∑ y ∈ U, ‖∑ i ∈ I, tensor (u i) (v i) x y‖ ^ 2) ≤
      16 * R ^ 2 * ε * (I.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by
  have h (x y : ι) :
      ‖∑ i ∈ I, tensor (u i) (v i) x y‖ ^ 2 ≤
        2 * ‖∑ i ∈ I, u i x * v i y‖ ^ 2 + 2 * ‖∑ i ∈ I, v i x * u i y‖ ^ 2 := by
    simp only [tensor, sum_add_distrib]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    linarith only [sq_nonneg (‖∑ i ∈ I, u i x * v i y‖ - ‖∑ i ∈ I, v i x * u i y‖)]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [mixed_energy he hu hv hmu hmv, mixed_energy he hv hu hmv hmu]

end Erdos657.Geometry
