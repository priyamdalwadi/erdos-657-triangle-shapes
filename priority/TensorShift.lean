import RichScale

/-!
# Turning a common label approximation into a discrepancy estimate
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {J ι : Type} {I : Finset J}

private theorem variance (I : Finset J) (T : J → ℂ) (b : ℂ) :
    (I.card : ℝ) * ∑ i ∈ I, ‖T i‖^2 ≤
      (I.card : ℝ) * (∑ i ∈ I, ‖T i - b‖^2) + ‖∑ i ∈ I, T i‖^2 := by
  have h (i : J) : ‖T i - b‖^2 = ‖T i‖^2 + ‖b‖^2 - 2*(T i * conj b).re := by
    simp only [Complex.sq_norm,Complex.normSq_sub]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Complex.re_sum,← sum_mul]
  let z := ∑ i ∈ I, T i
  have bound : 0 ≤ ‖z‖^2 + (I.card : ℝ)^2 * ‖b‖^2 - 2*I.card*(z * conj b).re := by
    have he : 0 ≤ ‖z - (I.card : ℂ) * b‖ ^ 2 := sq_nonneg _
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
      norm_mul,Complex.norm_natCast,mul_pow,map_mul,Complex.conj_natCast,
      mul_left_comm z (I.card : ℂ),Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he
    linarith only [he]
  unfold z at bound
  linarith only [bound]

private theorem triangle_sq (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]

def edgeCost (I : Finset J) (T e : J → ι → ι → ℂ) (x y : ι) : ℝ :=
  2 * (∑ i ∈ I, ‖e i x y‖^2) + 2 * ‖∑ i ∈ I, T i x y‖^2 / I.card

theorem edgeCost_nonneg (I : Finset J) (T e : J → ι → ι → ℂ) (x y : ι) :
    0 ≤ edgeCost I T e x y := by unfold edgeCost; positivity

theorem edgeCost_controls (hi : I.Nonempty) (T e : J → ι → ι → ℂ)
    (x y z w : ι) (b : ℂ)
    (h : ∀ i ∈ I, T i x y - T i z w - b = e i x y - e i z w) :
    (∑ i ∈ I, ‖T i x y - T i z w‖^2) ≤ edgeCost I T e x y + edgeCost I T e z w := by
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hv := variance I (fun i => T i x y - T i z w) b
  have he := sum_le_sum (s := I) fun i (hi : i ∈ I) =>
    show ‖T i x y - T i z w - b‖^2 ≤ 2*‖e i x y‖^2 + 2*‖e i z w‖^2 by
      rw [h i hi]; exact triangle_sq _ _
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  rw [sum_sub_distrib] at hv
  have hb := triangle_sq (∑ i ∈ I, T i x y) (∑ i ∈ I, T i z w)
  unfold edgeCost
  field_simp
  linarith only [hv,hb,mul_le_mul_of_nonneg_left he hm.le]

theorem edgeCost_total {U : Finset ι} {T e : J → ι → ι → ℂ} {A B : ℝ}
    (hi : I.Nonempty)
    (he : (∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, ‖e i x y‖^2) ≤ A * I.card * (U.card : ℝ)^2)
    (hT : (∑ x ∈ U, ∑ y ∈ U, ‖∑ i ∈ I, T i x y‖^2) ≤ B * (I.card : ℝ)^2 * U.card^2) :
    (∑ x ∈ U, ∑ y ∈ U, edgeCost I T e x y) ≤ (2*A + 2*B) * I.card * U.card^2 := by
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have eq : (∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, ‖e i x y‖^2) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ i ∈ I, ‖e i x y‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq] at he
  simp only [edgeCost,sum_add_distrib,← sum_div,← mul_sum]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hm.le,hT]

end Erdos657.Geometry
