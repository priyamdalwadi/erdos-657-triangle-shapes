import TensorBilinear

/-!
# The diagonal term in the two-order inequality

A separate phase at every pair bounds its absolute contribution, so
the estimate can be restricted to any subfamily of comparisons.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Derivative
open scoped Classical ComplexConjugate

variable {ι J : Type} {U : Finset ι} {I : Finset J}
  {u v : J → ι → ℂ} {M ε : ℝ}

theorem row_test {a : J → ℂ} (hM : 0 ≤ M) (he : 0 ≤ ε)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ M)
    (hm : mass U I u ≤ ε * I.card * (U.card : ℝ)^2) :
    (∑ y ∈ U, ‖∑ i ∈ I, a i * conj (u i y)‖) ≤ M * Real.sqrt ε * I.card * U.card := by
  let w y := phase (∑ i ∈ I, a i * conj (u i y))
  have e : (∑ y ∈ U, ‖∑ i ∈ I, a i * conj (u i y)‖) =
      ‖∑ i ∈ I, a i * dot U w (u i)‖ := by
    have t : (∑ i ∈ I, a i * dot U w (u i)) =
        ∑ y ∈ U, w y * ∑ i ∈ I, a i * conj (u i y) := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
    rw [t]
    simp_rw [w,phase_mul]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [e]
  have ht := dot_sum_bound zero_le_one he (g := w) (fun y _ => (phase_norm _).le) hm
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left ht hM).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)

def diagonalTerm (I : Finset J) (u v : J → ι → ℂ) (x y : ι) :=
  ‖∑ i ∈ I, conj (-tensor (u i) (v i) x y) * (2*u i x*v i x)‖

theorem diagonal_bound (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ M)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ M)
    (mu : mass U I u ≤ ε * I.card * (U.card : ℝ)^2)
    (mv : mass U I v ≤ ε * I.card * (U.card : ℝ)^2) :
    (∑ x ∈ U, ∑ y ∈ U, diagonalTerm I u v x y) ≤
      4*M^3 * Real.sqrt ε * I.card * (U.card : ℝ)^2 := by
  have per (x) (hx : x ∈ U) :
      (∑ y ∈ U, diagonalTerm I u v x y) ≤ 4*M^3 * Real.sqrt ε * I.card * U.card := by
    let a (i : J) (z : ℂ) := -(conj z * (2*u i x*v i x))
    have b (i : J) (h : i ∈ I) (z : ℂ) (hz : ‖z‖ ≤ M) : ‖a i z‖ ≤ 2*M^3 := by
      simp only [a,norm_neg,norm_mul,Complex.norm_conj,Complex.norm_two]
      exact (mul_le_mul hz (mul_le_mul (mul_le_mul_of_nonneg_left (hu i h x hx)
        (by norm_num)) (hv i h x hx) (norm_nonneg _) (by positivity)) (by positivity)
          hM).trans_eq (by ring)
    have hu' := row_test (by positivity : 0 ≤ 2*M^3) he
      (a := fun i => a i (u i x)) (fun i h => b i h _ (hu i h x hx)) mv
    have hv' := row_test (by positivity : 0 ≤ 2*M^3) he
      (a := fun i => a i (v i x)) (fun i h => b i h _ (hv i h x hx)) mu
    refine le_trans ?_ ((add_le_add hu' hv').trans_eq (by ring))
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold diagonalTerm
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [tensor,a,map_neg,map_add,map_mul]
    ring
  have h := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

#print axioms diagonal_bound
end Erdos657.Geometry
