import TensorBalance

/-!
# Bounded balancing scale from a positive tensor interaction

Applying the scalar quadratic inequality before summing gives an
estimate for every nonnegative scale. At the balancing scale, either
column energy bounds the weighted interaction. The two choices give
the two bounds on the scale.
-/
namespace Erdos657.Packing
open Finset
noncomputable section

variable {ι J : Type*} {U : Finset ι} {I : Finset J} {u v : J → ι → ℂ} {R η t : ℝ}

private theorem tensor_weight (ht : 0 ≤ t) (f g : ι → ℂ) (x y : ι) :
    2 * t * ‖tensor f g x y‖ ≤
      (t ^ 2 * ‖f x‖ ^ 2 + ‖g y‖ ^ 2) + (t ^ 2 * ‖f y‖ ^ 2 + ‖g x‖ ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le (f x * g y) (g x * f y))
    (by positivity : 0 ≤ 2 * t)).trans ?_
  rw [norm_mul, norm_mul]
  linarith only [sq_nonneg (t * ‖f x‖ - ‖g y‖), sq_nonneg (t * ‖f y‖ - ‖g x‖)]

theorem interaction_weight (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (ht : 0 ≤ t) :
    t * (∑ i ∈ I, interaction U (u i) (v i)) ≤
      (t ^ 2 * coordTotal U I u + coordTotal U I v) * U.card := by
  have h := sum_le_sum (s := I) fun i _ => sum_le_sum (s := U) fun x _ =>
    sum_le_sum (s := U) fun y _ => tensor_weight ht (u i) (v i) x y
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  unfold interaction coordTotal
  linarith only [h]

theorem coordTotal_upper (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R) :
    coordTotal U I u ≤ R ^ 2 * I.card * U.card := by
  calc
    _ ≤ ∑ _i ∈ I, ∑ _x ∈ U, R ^ 2 := sum_le_sum fun i hi =>
      sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hu i hi x hx) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem coordTotal_pos_of_interaction (h : 0 < ∑ i ∈ I, interaction U (u i) (v i)) :
    0 < coordTotal U I u := by
  have hn : 0 ≤ coordTotal U I u := by unfold coordTotal; positivity
  refine lt_of_le_of_ne hn fun he => h.ne ?_
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    show 0 ≤ ∑ x ∈ U, ‖u i x‖ ^ 2 by positivity)).mp he.symm
  symm
  refine sum_eq_zero fun i hi => ?_
  have hu (x : ι) (hx : x ∈ U) : u i x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg ‖u i y‖).mp (hz i hi) x hx))
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  simp [tensor, hu x hx, hu y hy]

theorem bounded_balance (hU : U.Nonempty) (hI : I.Nonempty) (_hR : 0 < R) (hη : 0 < η)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ R)
    (h : η * I.card * (U.card : ℝ) ^ 2 ≤ ∑ i ∈ I, interaction U (u i) (v i)) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 * coordTotal U I u = coordTotal U I v ∧
      t ≤ 2 * R ^ 2 / η ∧ t⁻¹ ≤ 2 * R ^ 2 / η := by
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hn : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  have hp : 0 < ∑ i ∈ I, interaction U (u i) (v i) :=
    lt_of_lt_of_le (by positivity) h
  have hp' : 0 < ∑ i ∈ I, interaction U (v i) (u i) := by
    refine hp.trans_eq (sum_congr rfl fun i _ => ?_)
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [tensor, add_comm]
  obtain ⟨t,ht,he⟩ := exists_balance (coordTotal_pos_of_interaction hp)
    (coordTotal_pos_of_interaction hp')
  have hs := (mul_le_mul_of_nonneg_left h ht.le).trans (interaction_weight U I u v ht.le)
  refine ⟨t, ht, he, (le_div_iff₀ hη).mpr ?_, (le_div_iff₀ hη).mpr ?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (I.card : ℝ) * (U.card : ℝ) ^ 2)
    rw [he] at hs
    linarith only [hs, mul_le_mul_of_nonneg_right (coordTotal_upper hv) hn.le]
  · rw [inv_mul_le_iff₀ ht]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < t * I.card * (U.card : ℝ) ^ 2)
    rw [← he] at hs
    linarith only [hs, mul_le_mul_of_nonneg_right (coordTotal_upper hu)
      (by positivity : 0 ≤ t ^ 2 * U.card)]

end
end Erdos657.Packing
