import Erdos657.Perturb

/-!
# Distance from a scalar variation

For an arbitrary centered configuration in split coordinates with
covariance bounded below by κ, every centered velocity orthogonal to the
two coordinate scalings has mean squared edge variation at least 2κ times
its mean squared norm. This remains true after subtracting *any* multiple
of the squared distances.

We work with ordered pairs including the diagonal throughout.
-/

namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*} {U : Finset ι}

def edgeEnergy (U : Finset ι) (A : ι → ι → ℂ) :=
  ∑ i ∈ U, ∑ j ∈ U, ‖A i j‖ ^ 2

def lengthSq (X : ι → Vec) (i j : ι) := distSq (X i) (X j)

section Kernels

private def pairing (U : Finset ι) (A B : ι → ι → ℂ) :=
  ∑ i ∈ U, ∑ j ∈ U, conj (A i j) * B i j

private def flip (A : ι → ι → ℂ) (i j : ι) := A j i

private def box (X W : ι → Vec) (i j : ι) := polar (X i) (W j)

private theorem pair_add_left (U : Finset ι) (A B C : ι → ι → ℂ) :
    pairing U (A + B) C = pairing U A C + pairing U B C := by
  simp only [pairing, Pi.add_apply, map_add, add_mul, sum_add_distrib]

private theorem pair_add_right (U : Finset ι) (A B C : ι → ι → ℂ) :
    pairing U A (B + C) = pairing U A B + pairing U A C := by
  simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]

private theorem pair_flip (U : Finset ι) (A B : ι → ι → ℂ) :
    pairing U (flip A) (flip B) = pairing U A B :=
  sum_comm

private theorem pair_separable (U : Finset ι) (x y u v : ι → ℂ) :
    pairing U (fun i j => x i * y j) (fun i j => u j * v i) =
      corr U x v * corr U y u := by
  unfold pairing corr
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

private theorem corr_reverse (U : Finset ι) (x y : ι → ℂ) :
    corr U y x = conj (corr U x y) := by
  simp only [corr, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

private theorem corr_product (U : Finset ι) (x y : ι → ℂ) :
    0 ≤ (corr U x y * corr U y x).re := by
  rw [corr_reverse U x y, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Only the second orthogonality constraint is needed for positivity
of the mixed term after symmetrization. -/
private theorem pair_flip_nonneg {X W : ι → Vec}
    (h : corr U (fun i => (X i).2) (fun i => (W i).2) = 0) :
    0 ≤ (pairing U (box X W) (flip (box X W))).re := by
  let x := fun i => (X i).1
  let y := fun i => (X i).2
  let u := fun i => (W i).1
  let v := fun i => (W i).2
  have h' : corr U v y = 0 := by rw [corr_reverse, show corr U y v = 0 from h, map_zero]
  change 0 ≤ (pairing U ((fun i j => x i * v j) + (fun i j => y i * u j))
    ((fun i j => x j * v i) + (fun i j => y j * u i))).re
  rw [pair_add_left, pair_add_right, pair_add_right, pair_separable,
    pair_separable, pair_separable, pair_separable, h', show corr U y v = 0 from h,
    mul_zero, zero_mul, add_zero, zero_add, Complex.add_re]
  exact add_nonneg (corr_product U x v) (corr_product U y u)

private theorem edge_add (U : Finset ι) (A B : ι → ι → ℂ) :
    edgeEnergy U (A + B) =
      edgeEnergy U A + edgeEnergy U B + 2 * (pairing U A B).re := by
  unfold edgeEnergy pairing
  simp only [Pi.add_apply, Complex.re_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [add_comm (A i j), Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_add, mul_comm (B i j), add_comm (Complex.normSq (B i j))]

private theorem edge_sub (U : Finset ι) (A B : ι → ι → ℂ) :
    edgeEnergy U (A - B) =
      edgeEnergy U A + edgeEnergy U B - 2 * (pairing U A B).re := by
  unfold edgeEnergy pairing
  simp only [Pi.sub_apply, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [norm_sub_rev, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_sub, mul_comm (B i j), add_comm]

private theorem remove_diagonal {X W : ι → Vec}
    (hx : Centered U X) (hw : Centered U W) :
    edgeEnergy U (box X W + flip (box X W)) ≤ edgeEnergy U (variation X W) := by
  let A := fun i (_ : ι) => polar (X i) (W i)
  let B := box X W + flip (box X W)
  have he : variation X W = (A + flip A) - B := by
    funext i j
    simp only [variation, A, B, flip, box, polar, Pi.sub_apply, Pi.add_apply]
    ring
  have hr (i : ι) : ∑ j ∈ U, B i j = 0 := by
    simp only [B, Pi.add_apply, box, flip, polar, sum_add_distrib, ← mul_sum, ← sum_mul,
      hx.1, hx.2, hw.1, hw.2, zero_mul, mul_zero, add_zero]
  have hz : pairing U A B = 0 := by
    simp only [pairing, A, ← mul_sum, hr, mul_zero, sum_const_zero]
  have hz' : pairing U (flip A) B = 0 := by
    have hh : flip B = B := by funext i j; exact add_comm _ _
    simpa only [hh, hz] using pair_flip U A B
  rw [he, edge_sub, pair_add_left, hz, hz', add_zero, Complex.zero_re, mul_zero, sub_zero]
  exact le_add_of_nonneg_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

private theorem edge_box_lower {X W : ι → Vec} {κ : ℝ}
    (hc : Coercive U U X κ) :
    κ * U.card * (∑ i ∈ U, energy (W i)) ≤ edgeEnergy U (box X W) := by
  unfold edgeEnergy
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [sub_zero, box] using hc (W i) 0

theorem variation_coercive {X W : ι → Vec} {κ : ℝ}
    (hx : Centered U X) (hw : Centered U W) (hc : Coercive U U X κ)
    (h : corr U (fun i => (X i).2) (fun i => (W i).2) = 0) :
    2 * κ * U.card * (∑ i ∈ U, energy (W i)) ≤ edgeEnergy U (variation X W) := by
  refine le_trans ?_ (remove_diagonal hx hw)
  have hflip : edgeEnergy U (flip (box X W)) = edgeEnergy U (box X W) := sum_comm
  rw [edge_add, hflip]
  linarith only [pair_flip_nonneg h, edge_box_lower (W := W) hc]

end Kernels

private theorem shift_increases {x u : ι → ℂ} (h : corr U x u = 0) (c : ℂ) :
    (∑ i ∈ U, ‖u i‖ ^ 2) ≤ ∑ i ∈ U, ‖u i - c * x i‖ ^ 2 := by
  have hc : corr U (fun i => c * x i) u = 0 := by
    simp only [corr, map_mul, mul_assoc, ← mul_sum, show (∑ i ∈ U, conj (x i) * u i) = 0 from h,
      mul_zero]
  have he : (∑ i ∈ U, ‖u i - c * x i‖ ^ 2) =
      (∑ i ∈ U, ‖c * x i‖ ^ 2) + (∑ i ∈ U, ‖u i‖ ^ 2) -
      2 * (corr U (fun i => c * x i) u).re := by
    rw [corr, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
      mul_comm (u i), add_comm]
  rw [he, hc, Complex.zero_re, mul_zero, sub_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- A uniform lower bound even modulo an arbitrary scalar change of all
squared distances. No comparison or counting hypotheses are needed. -/
theorem distance_from_scaling {X V : ι → Vec} {κ : ℝ}
    (hκ : 0 < κ) (hx : Centered U X) (hv : Centered U V)
    (hc : Coercive U U X κ) (ho : Orthogonal U X V) (c : ℂ) :
    2 * κ * U.card * (∑ i ∈ U, energy (V i)) ≤
      edgeEnergy U (fun i j => variation X V i j - c * lengthSq X i j) := by
  let W := fun i => ((V i).1 - c * (X i).1, (V i).2)
  have hw : Centered U W := by
    simp only [Centered, W, sum_sub_distrib, ← mul_sum, hx.1, hv.1, hv.2, mul_zero,
      sub_zero, and_self]
  have he : variation X W = fun i j => variation X V i j - c * lengthSq X i j := by
    funext i j
    simp only [variation, W, lengthSq, distSq]
    ring
  rw [← he]
  refine le_trans ?_ (variation_coercive hx hw hc ho.2)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [energy, W, sum_add_distrib]
  exact add_le_add (shift_increases ho.1 c) le_rfl

theorem regular_coercive {Q : ι → Core.Point} {X : ι → Vec} {α κ : ℝ}
    (hn : U.Nonempty) (hκ : 0 < κ) (hr : Regular U Q X α κ) :
    Coercive U U X κ := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨J, hJ, hs, _, hvar⟩ := hr i hi
  have h := coercive_of_variance (by positivity : 0 ≤ 2 * κ) hs hvar
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  intro v c
  exact (h v c).trans (sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _)

end
end Erdos657.Velocity
