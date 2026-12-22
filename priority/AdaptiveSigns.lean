import AdaptiveLaw

/-!
# Controlling the signs and the shift diameter on an anchored domain
-/

noncomputable section
namespace Erdos657.Geometry.Grid

variable {m q x y w u v z : ℂ} {δ r : ℝ}

private theorem inverse_close (h : ‖q-1‖ ≤ 1/4) :
    ‖q⁻¹-1‖ ≤ 1/2 ∧ ‖q⁻¹‖ ≤ 2 := by
  have pos : 3/4 ≤ ‖q‖ := by
    have a := norm_sub_le q (q-1)
    rw [show q-(q-1) = 1 by ring,norm_one] at a
    linarith
  have nz : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have small : ‖q⁻¹-1‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nz)
    rw [← norm_mul,mul_sub,mul_inv_cancel₀ nz,mul_one,norm_sub_rev]
    linarith
  refine ⟨small,?_⟩
  have b := norm_add_le (q⁻¹-1) 1
  rw [sub_add_cancel,norm_one] at b
  linarith

theorem height_signs (hm : ‖m-1‖ ≤ 1/4) (hq : ‖q-1‖ ≤ 1/4) :
    ‖m⁻¹‖ ≤ 2 ∧ ‖-q⁻¹‖ ≤ 2 ∧ 1 ≤ ‖m⁻¹ - (-q⁻¹)‖ := by
  obtain ⟨a,b⟩ := inverse_close hm
  obtain ⟨c,d⟩ := inverse_close hq
  rw [norm_neg]
  refine ⟨b,d,?_⟩
  have e := norm_sub_le (m⁻¹ - (-q⁻¹)) ((m⁻¹-1)+(q⁻¹-1))
  rw [show m⁻¹ - (-q⁻¹) - ((m⁻¹-1)+(q⁻¹-1)) = 2 by ring] at e
  norm_num at e
  rw [sub_neg_eq_add]
  linarith only [a,c,e,norm_add_le (m⁻¹-1) (q⁻¹-1)]

theorem reverse_anchor (hr : 0 < r) (gap : 8*r ≤ ‖w‖) (near : ‖w-x‖ ≤ r)
    (tube : ‖y-x‖ ≤ r) (hit : q*w = y) : ‖q-1‖ ≤ 1/4 := by
  apply le_of_mul_le_mul_right _ (show 0 < ‖w‖ by linarith)
  rw [← norm_mul,sub_mul,hit,one_mul]
  rw [norm_sub_rev] at near
  linarith only [norm_sub_le_norm_sub_add_norm_sub y x w,near,tube,gap]

theorem reverse_shift (hq : ‖q-1‖ ≤ 1/4) (first : q*w = v) (second : z = q*u)
    (source : ‖v-u‖ ≤ δ) (target : ‖z-w‖ ≤ δ) :
    ‖w-u‖ ≤ 6*δ := by
  have plus : 1 ≤ 2*‖q+1‖ := by
    have e := norm_sub_le (q+1) (q-1)
    rw [show q+1-(q-1) = 2 by ring] at e
    norm_num at e
    linarith only [hq,e]
  have s := tilt_bound plus first second source target
  have t : ‖z-u‖ ≤ 5*δ := by rw [second,← sub_one_mul,norm_mul]; exact s
  rw [norm_sub_rev] at target
  linarith only [t,target,norm_sub_le_norm_sub_add_norm_sub w z u]

#print axioms height_signs
#print axioms reverse_anchor
#print axioms reverse_shift
end Erdos657.Geometry.Grid
