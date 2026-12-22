import GridRankCapture

/-!
# Horizontal extent forced by a transverse separation

Normalize the candidate line to Y=X. All variables in the algebraic
estimates are coordinate differences, and δ bounds the oscillation
of Y−X. The direct horizontal multiplier is m. In the reversing law
the source Y difference is q times the target X difference.
-/

noncomputable section
namespace Erdos657.Geometry.Grid

variable {x y u v w z q m : ℂ} {M η δ : ℝ}

theorem tilt_bound (hq : 1 ≤ 2 * ‖q+1‖)
    (first : q*w = v) (second : z = q*u)
    (source : ‖v-u‖ ≤ δ) (target : ‖z-w‖ ≤ δ) :
    ‖q-1‖ * ‖u‖ ≤ 5*δ := by
  have t : (q+1)*((q-1)*u) = q*(z-w)+(v-u) := by
    rw [second,← first]
    ring
  have h : ‖(q+1)*((q-1)*u)‖ ≤ ‖q‖*δ+δ := by
    rw [t]
    refine (norm_add_le _ _).trans (add_le_add ?_ source)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left target (norm_nonneg _)
  rw [norm_mul,norm_mul] at h
  have a : ‖q‖ ≤ ‖q+1‖ + 1 := by
    simpa using norm_sub_le (q+1) 1
  have b : ‖q‖ + 1 ≤ 5 * ‖q+1‖ := by linarith only [a,hq]
  apply le_of_mul_le_mul_left _ (show 0 < ‖q+1‖ by linarith)
  linarith only [h,mul_le_mul_of_nonneg_right b ((norm_nonneg _).trans source)]

theorem tilt_sign (small : ‖m-1‖ ≤ 1/4) (same : y = q*(m*x))
    (gap : 4*δ ≤ ‖x‖) (source : ‖y-x‖ ≤ δ) (pos : 0 < δ) :
    1 ≤ 2*‖q+1‖ := by
  have h : ‖(2:ℂ)*x‖ ≤ ‖(q+1)*(m*x)‖ + (‖y-x‖ + ‖(m-1)*x‖) := by
    have e : (2:ℂ)*x = (q+1)*(m*x)-((y-x)+(m-1)*x) := by rw [same]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  rw [norm_mul,norm_mul,norm_mul,norm_mul] at h
  norm_num at h
  have b : ‖m‖ ≤ 2 := by
    have a := norm_add_le (m-1) 1
    rw [sub_add_cancel,norm_one] at a
    linarith only [a,small]
  apply le_of_mul_le_mul_right _ (show 0 < ‖x‖ by linarith)
  have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (norm_nonneg x))
    (norm_nonneg (q+1))
  linarith only [gap,source,h,t,mul_le_mul_of_nonneg_right small (norm_nonneg x),norm_nonneg x]

theorem reverse_stretch (pos : 0 < δ) (eta : 0 < η) (small : ‖m-1‖ ≤ 1/4)
    (same : y = q*(m*x)) (gap : 4*δ ≤ ‖x‖)
    (source : ‖y-x‖ ≤ δ) (separated : η*δ ≤ ‖y-x‖)
    (direct : ‖m-1‖ * ‖u‖ ≤ M*δ)
    (first : q*w = v) (second : z = q*u)
    (h : ‖v-u‖ ≤ δ) (j : ‖z-w‖ ≤ δ) :
    ‖u‖ ≤ ((10+M)/η) * ‖x‖ := by
  have a := tilt_bound (tilt_sign small same gap source pos) first second h j
  have b : ‖m‖ ≤ 2 := by
    have s := norm_add_le (m-1) 1
    rw [sub_add_cancel,norm_one] at s
    linarith only [s,small]
  have e : y-x = (q-1)*(m*x) + (m-1)*x := by rw [same]; ring
  rw [e] at separated
  have c := separated.trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,norm_mul] at c
  have d := mul_le_mul_of_nonneg_right c (norm_nonneg u)
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul a b (norm_nonneg _) (by positivity)) (norm_nonneg x)
  rw [div_mul_eq_mul_div,le_div_iff₀ eta]
  apply le_of_mul_le_mul_left _ pos
  linarith only [d,t,mul_le_mul_of_nonneg_right direct (norm_nonneg x)]

#print axioms reverse_stretch

end Erdos657.Geometry.Grid
