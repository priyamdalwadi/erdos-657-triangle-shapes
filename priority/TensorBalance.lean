import TensorScale

/-!
# Controlling the two column energies after centering

Each squared column norm fluctuates around a constant by twice a
real inner product with the mean column. The Gram masses bound the
variance of those inner products. This also bounds the loss from
negative correlation between the energies of the two coordinates.
-/
namespace Erdos657.Packing
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {ι J : Type*} {U : Finset ι} {I : Finset J} {a b : J → ι → ℂ} {R t : ℝ}

theorem noise_energy_identity {i : J} (ha : ∑ x ∈ U, ‖a i x‖ ^ 2 = U.card) :
    (∑ x ∈ U, ‖noise I a i x‖ ^ 2) =
      ((U.card : ℝ) - ∑ x ∈ U, ‖center I a x‖ ^ 2) -
        2 * (dot U (noise I a i) (center I a)).re := by
  have e (x : ι) : ‖a i x‖ ^ 2 =
      ‖noise I a i x‖ ^ 2 + ‖center I a x‖ ^ 2 +
        2 * (noise I a i x * conj (center I a x)).re := by
    simp only [Complex.sq_norm]
    rw [← Complex.normSq_add, noise, sub_add_cancel]
  simp_rw [e] at ha
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum] at ha
  unfold dot
  linarith only [ha]

theorem noise_energy_fluctuation (hR : 0 < R)
    (ha : ∀ i ∈ I, ∑ x ∈ U, ‖a i x‖ ^ 2 = U.card)
    (hra : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) :
    ∃ (c : ℝ) (f : J → ℝ), (∑ i ∈ I, f i) = 0 ∧
      (∀ i ∈ I, (∑ x ∈ U, ‖noise I a i x‖ ^ 2) = c - 2 * f i) ∧
      (∑ i ∈ I, f i ^ 2) ≤ R ^ 2 * mass U I (noise I a) := by
  let m := center I a
  let h : ι → ℂ := fun x => conj (m x)
  have hb : ∀ x ∈ U, ‖h x‖ ≤ R := by
    intro x hx
    rw [show h x = conj (m x) by rfl, RCLike.norm_conj]
    exact center_norm hR.le fun i hi => hra i hi x hx
  refine ⟨U.card - ∑ x ∈ U, ‖m x‖ ^ 2, fun i => (dot U (noise I a i) m).re, ?_,
    fun i hi => noise_energy_identity (ha i hi), ?_⟩
  · rw [← Complex.re_sum, dot_zero, Complex.zero_re]
  apply le_trans _ (test_bound I (noise I a) U h hb)
  refine sum_le_sum fun i _ => ?_
  have e : test U h (noise I a i) = dot U (noise I a i) m := by
    simp only [test, h, dot, mul_comm]
  rw [e, Complex.sq_norm, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

private theorem fluctuation_product {A B f g : J → ℝ} {c d : ℝ}
    (hf : (∑ i ∈ I, f i) = 0) (hg : (∑ i ∈ I, g i) = 0)
    (ha : ∀ i ∈ I, A i = c - 2 * f i) (hb : ∀ i ∈ I, B i = d - 2 * g i) :
    (∑ i ∈ I, A i) * (∑ i ∈ I, B i) ≤
      I.card * (∑ i ∈ I, A i * B i) +
        2 * (I.card : ℝ) * ((∑ i ∈ I, f i ^ 2) + ∑ i ∈ I, g i ^ 2) := by
  have h (i : J) (hi : i ∈ I) :
      c * d - 2 * (d * f i + c * g i) ≤ A i * B i + 2 * (f i ^ 2 + g i ^ 2) := by
    rw [ha i hi, hb i hi]
    linarith only [sq_nonneg (f i + g i)]
  have he := sum_le_sum h
  rw [sum_congr rfl ha, sum_congr rfl hb]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    hf, hg, mul_zero, add_zero, sub_zero] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg I.card)]

theorem coordTotal_product (hR : 0 < R)
    (ha : ∀ i ∈ I, ∑ x ∈ U, ‖a i x‖ ^ 2 = U.card)
    (hb : ∀ i ∈ I, ∑ x ∈ U, ‖b i x‖ ^ 2 = U.card)
    (hra : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R)
    (hrb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R) :
    coordTotal U I (noise I a) * coordTotal U I (noise I b) ≤
      I.card * (∑ i ∈ I, (∑ x ∈ U, ‖noise I a i x‖ ^ 2) *
        (∑ y ∈ U, ‖noise I b i y‖ ^ 2)) +
      2 * (I.card : ℝ) * R ^ 2 * (mass U I (noise I a) + mass U I (noise I b)) := by
  obtain ⟨c,f,hf,hA,hf'⟩ := noise_energy_fluctuation hR ha hra
  obtain ⟨d,g,hg,hB,hg'⟩ := noise_energy_fluctuation hR hb hrb
  refine (fluctuation_product hf hg hA hB).trans (add_le_add le_rfl ?_)
  rw [mul_assoc (2 * (I.card : ℝ)), mul_add (R ^ 2)]
  exact mul_le_mul_of_nonneg_left (add_le_add hf' hg') (by positivity)

theorem scaledDiag_noise (hR : 0 < R)
    (ha : ∀ i ∈ I, ∑ x ∈ U, ‖a i x‖ ^ 2 = U.card)
    (hb : ∀ i ∈ I, ∑ x ∈ U, ‖b i x‖ ^ 2 = U.card)
    (hra : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R)
    (hrb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (ht : 0 < t)
    (h : t ^ 2 * coordTotal U I (noise I a) = coordTotal U I (noise I b)) :
    (∑ x ∈ U, ∑ y ∈ U, scaledDiag I (noise I a) (noise I b) t x *
      scaledDiag I (noise I a) (noise I b) t y) ≤
      2 * (I.card : ℝ) * (∑ x ∈ U, ∑ y ∈ U, tensorSq I (noise I a) (noise I b) x y) +
      4 * (2 * (I.card : ℝ) * R ^ 2 * (mass U I (noise I a) + mass U I (noise I b))) :=
  scaledDiag_product ht h (coordTotal_product hR ha hb hra hrb)

end
end Erdos657.Packing
