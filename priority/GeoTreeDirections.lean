import GeoTreeComplex

/-!
# A uniformly transverse projection of a finite center alphabet

Each ordered pair rules out at most one of a bounded list of slopes.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset
open scoped Classical

def distortion (B : ℕ) : ℝ := 4 * ((B:ℝ)^2+2)^2

private def direction (N i : ℕ) : ℂ := ⟨1/((N:ℝ)+1),(i:ℝ)/((N:ℝ)+1)⟩

private theorem direction_unit {i N : ℕ} (hi : i < N) : ‖direction N i‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |1/((N:ℝ)+1)| + |(i:ℝ)/((N:ℝ)+1)| ≤ 1
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),← add_div]
  exact div_le_one_of_le₀ (by linarith only [(Nat.cast_le (α := ℝ)).mpr hi.le]) (by positivity)

private theorem raw_error {i N : ℕ} {z : ℂ}
    (h : 4*((N:ℝ)+1)^2 * |(direction N i * z).re| < ‖z‖) :
    |z.re - i*z.im| < ‖z‖ / (4*((N:ℝ)+1)) := by
  have e : (direction N i * z).re = (z.re-i*z.im)/((N:ℝ)+1) := by
    change 1/((N:ℝ)+1)*z.re-(i:ℝ)/((N:ℝ)+1)*z.im = _
    ring
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < N+1)] at h
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_eq_of_lt (by field_simp) h

private theorem slope_unique {i j N : ℕ} {z : ℂ} (hi : i < N)
    (li : 4*((N:ℝ)+1)^2 * |(direction N i*z).re| < ‖z‖)
    (lj : 4*((N:ℝ)+1)^2 * |(direction N j*z).re| < ‖z‖) : ¬ i < j := by
  intro h
  let u := ‖z‖/(4*((N:ℝ)+1))
  have pi : |z.re - i*z.im| < u := raw_error li
  have pj : |z.re - j*z.im| < u := raw_error lj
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

theorem exists_projection {ι : Type} (P : Finset ι) (Z : ι → ℂ) {B : ℕ}
    (small : (P.image Z).card ≤ B) : ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ separated P Z ω (distortion B) := by
  let N := B^2+1
  let U := P.image Z
  let bad (p : ℂ × ℂ) := (range N).filter fun i =>
    4*((N:ℝ)+1)^2 * |(direction N i*(p.2-p.1)).re| < ‖p.2-p.1‖
  have one (p : ℂ × ℂ) : (bad p).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,li⟩ := mem_filter.mp hi
    obtain ⟨hj,lj⟩ := mem_filter.mp hj
    exact le_antisymm (not_lt.mp (slope_unique (mem_range.mp hj) lj li))
      (not_lt.mp (slope_unique (mem_range.mp hi) li lj))
  have ex : ¬ range N ⊆ (U ×ˢ U).biUnion bad := by
    intro s
    have bound := ((card_le_card s).trans card_biUnion_le).trans
      (sum_le_sum (fun p _ => one p))
    rw [card_range,sum_const,smul_eq_mul,mul_one,card_product] at bound
    have le := bound.trans (Nat.mul_le_mul small small)
    unfold N at le
    rw [sq] at le
    omega
  obtain ⟨i,hi,no⟩ := not_subset.mp ex
  refine ⟨direction N i,direction_unit (mem_range.mp hi),?_⟩
  intro x hx y hy
  have t : ¬ i ∈ bad (Z x,Z y) := fun h => no (mem_biUnion.mpr
    ⟨(Z x,Z y),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,h⟩)
  have le := le_of_not_gt (show ¬ (4*((N:ℝ)+1)^2 * |(direction N i*(Z y-Z x)).re|
    < ‖Z y-Z x‖) from fun e => t (mem_filter.mpr ⟨hi,e⟩))
  unfold project distortion
  rw [← Complex.sub_re,← mul_sub]
  convert le using 2
  unfold N
  push_cast
  ring

#print axioms exists_projection
end Erdos657.Geometry.Tree
