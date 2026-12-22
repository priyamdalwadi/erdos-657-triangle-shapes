import GeoTreeDetect

/-!
# Weighted real projections of exact length tests

The loss depends only on the allowed exceptional mass, independently
of the number of centers or target levels.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

def lossFactor (m : ℕ) : ℝ := 4*((m:ℝ)+1)^2
theorem lossFactor_pos (m : ℕ) : 0 < lossFactor m := by unfold lossFactor; positivity

private def axis (N i : ℕ) : ℂ := ⟨1/((N:ℝ)+1),(i:ℝ)/((N:ℝ)+1)⟩

private theorem axis_unit {i N : ℕ} (hi : i < N) : ‖axis N i‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |1/((N:ℝ)+1)| + |(i:ℝ)/((N:ℝ)+1)| ≤ 1
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),← add_div]
  exact div_le_one_of_le₀ (by linarith only [(Nat.cast_le (α := ℝ)).mpr hi.le]) (by positivity)

private theorem axis_error {i N : ℕ} {z : ℂ}
    (h : 4*((N:ℝ)+1)^2 * |(axis N i * z).re| < ‖z‖) :
    |z.re - i*z.im| < ‖z‖ / (4*((N:ℝ)+1)) := by
  have e : (axis N i * z).re = (z.re-i*z.im)/((N:ℝ)+1) := by
    change 1/((N:ℝ)+1)*z.re-(i:ℝ)/((N:ℝ)+1)*z.im = _
    ring
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < N+1)] at h
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_eq_of_lt (by field_simp) h

private theorem axis_unique {i j N : ℕ} {z : ℂ} (hi : i < N)
    (li : 4*((N:ℝ)+1)^2 * |(axis N i*z).re| < ‖z‖)
    (lj : 4*((N:ℝ)+1)^2 * |(axis N j*z).re| < ‖z‖) : ¬ i < j := by
  intro h
  let u := ‖z‖/(4*((N:ℝ)+1))
  have pi : |z.re - i*z.im| < u := axis_error li
  have pj : |z.re - j*z.im| < u := axis_error lj
  have step : (1:ℝ) ≤ (j:ℝ)-i := by
    have v := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_succ] at v
    linarith
  have im : |z.im| ≤ u+u := by
    have k := (abs_sub _ _).trans (add_le_add pi.le pj.le)
    rw [show (z.re-i*z.im)-(z.re-j*z.im) = ((j:ℝ)-i)*z.im by ring,
      abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (j:ℝ)-i by linarith)] at k
    exact (le_mul_of_one_le_left (abs_nonneg _) step).trans k
  have re := abs_add_le (z.re-i*z.im) (i*z.im)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)] at re
  have m := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hi.le) im
    (abs_nonneg _) (Nat.cast_nonneg _)
  have eq : u*(4*((N:ℝ)+1)) = ‖z‖ := div_mul_cancel₀ _ (by positivity)
  have nn : 0 ≤ u := (abs_nonneg _).trans pi.le
  linarith only [pi,re,im,m,eq,nn,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) nn,Complex.norm_le_abs_re_add_abs_im z]

theorem weighted_projection {ι : Type} {m : ℕ} (hm : 0 < m) (I : Finset ι)
    (Z : ι → ℂ) (μ : ι → ℝ) (nn : ∀ i ∈ I, 0 ≤ μ i) :
    ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ ∃ B ⊆ I, (m:ℝ)*(∑ i ∈ B, μ i) ≤ (∑ i ∈ I, μ i) ∧
      ∀ i ∈ I, i ∉ B → ‖Z i‖ ≤ lossFactor m * |(ω*Z i).re| := by
  let bad (j : ℕ) (i : ι) := lossFactor m * |(axis m j*Z i).re| < ‖Z i‖
  let B (j : ℕ) := I.filter (bad j)
  let cost j := ∑ i ∈ B j, μ i
  have one (i : ι) : ((range m).filter fun j => bad j i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,a⟩ := mem_filter.mp hx
    obtain ⟨hy,b⟩ := mem_filter.mp hy
    exact le_antisymm (not_lt.mp (axis_unique (mem_range.mp hy) b a))
      (not_lt.mp (axis_unique (mem_range.mp hx) a b))
  have cap : ∑ j ∈ range m, cost j ≤ ∑ i ∈ I, μ i := by
    simp only [cost,B,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn i hi) (by exact_mod_cast one i)
  obtain ⟨j,hj,lo⟩ := exists_min_image (range m) cost (nonempty_range_iff.mpr hm.ne')
  have total := (sum_le_sum lo).trans cap
  rw [sum_const,nsmul_eq_mul,card_range] at total
  exact ⟨axis m j,axis_unit (mem_range.mp hj),B j,filter_subset _ _,total,fun i hi ne =>
    le_of_not_gt fun h => ne (mem_filter.mpr ⟨hi,h⟩)⟩

#print axioms weighted_projection
end Erdos657.Geometry.Tree
