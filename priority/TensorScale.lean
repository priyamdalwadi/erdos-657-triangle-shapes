import Erdos657.Packing

/-!
# Scaling the two residual coordinates

The squared norm of the symmetric tensor contains a nonnegative
cross term. Balancing the total energies before summing over sites
bounds the product of the diagonal weights by the tensor energy
and the error in the product of the two column energies.
-/
namespace Erdos657.Packing
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {ι J : Type*}

theorem tensor_sq_identity (U : Finset ι) (u v : ι → ℂ) :
    (∑ x ∈ U, ∑ y ∈ U, ‖tensor u v x y‖ ^ 2) =
      2 * (∑ x ∈ U, ‖u x‖ ^ 2) * (∑ y ∈ U, ‖v y‖ ^ 2) + 2 * ‖dot U u v‖ ^ 2 := by
  have e (x y : ι) : tensor u v x y * conj (tensor u v x y) =
      (u x * conj (u x)) * (v y * conj (v y)) +
      (v x * conj (v x)) * (u y * conj (u y)) +
      (u x * conj (v x)) * (v y * conj (u y)) +
      (v x * conj (u x)) * (u y * conj (v y)) := by
    simp only [tensor, map_add, map_mul]
    ring
  have p (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    ← dot_self, ← dot_self, p, ← dot_flip, Complex.ofReal_ofNat]
  simp only [Complex.ofReal_sum, p, e, sum_add_distrib, ← mul_sum, ← sum_mul, dot]
  ring

theorem tensor_sq_bound (U : Finset ι) (u v : ι → ℂ) :
    2 * (∑ x ∈ U, ‖u x‖ ^ 2) * (∑ y ∈ U, ‖v y‖ ^ 2) ≤
      ∑ x ∈ U, ∑ y ∈ U, ‖tensor u v x y‖ ^ 2 := by
  rw [tensor_sq_identity]
  exact le_add_of_nonneg_right (by positivity)

def coordTotal (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) : ℝ :=
  ∑ i ∈ I, ∑ x ∈ U, ‖u i x‖ ^ 2

def scaledDiag (I : Finset J) (u v : J → ι → ℂ) (t : ℝ) (x : ι) : ℝ :=
  ∑ i ∈ I, (t * ‖u i x‖ ^ 2 + t⁻¹ * ‖v i x‖ ^ 2)

def tensorSq (I : Finset J) (u v : J → ι → ℂ) (x y : ι) : ℝ :=
  ∑ i ∈ I, ‖tensor (u i) (v i) x y‖ ^ 2

theorem scaledDiag_sum (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (t : ℝ) :
    (∑ x ∈ U, scaledDiag I u v t x) =
      t * coordTotal U I u + t⁻¹ * coordTotal U I v := by
  unfold scaledDiag coordTotal
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum]

theorem tensorSq_sum (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) :
    2 * (∑ i ∈ I, (∑ x ∈ U, ‖u i x‖ ^ 2) * (∑ y ∈ U, ‖v i y‖ ^ 2)) ≤
      ∑ x ∈ U, ∑ y ∈ U, tensorSq I u v x y := by
  unfold tensorSq
  calc
    _ ≤ ∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, ‖tensor (u i) (v i) x y‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact tensor_sq_bound U _ _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

variable {U : Finset ι} {I : Finset J} {u v : J → ι → ℂ} {t τ : ℝ}

theorem exists_balance (ha : 0 < coordTotal U I u) (hb : 0 < coordTotal U I v) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 * coordTotal U I u = coordTotal U I v := by
  refine ⟨Real.sqrt (coordTotal U I v / coordTotal U I u), by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ha.ne']

theorem scaledDiag_identity (ht : 0 < t)
    (h : t ^ 2 * coordTotal U I u = coordTotal U I v) :
    (∑ x ∈ U, ∑ y ∈ U, scaledDiag I u v t x * scaledDiag I u v t y) =
      4 * (coordTotal U I u * coordTotal U I v) := by
  simp only [← mul_sum, ← sum_mul, scaledDiag_sum, ← h]
  field_simp
  ring

theorem scaledDiag_product (ht : 0 < t)
    (h : t ^ 2 * coordTotal U I u = coordTotal U I v)
    (hτ : coordTotal U I u * coordTotal U I v ≤
      I.card * (∑ i ∈ I, (∑ x ∈ U, ‖u i x‖ ^ 2) * (∑ y ∈ U, ‖v i y‖ ^ 2)) + τ) :
    (∑ x ∈ U, ∑ y ∈ U, scaledDiag I u v t x * scaledDiag I u v t y) ≤
      2 * (I.card : ℝ) * (∑ x ∈ U, ∑ y ∈ U, tensorSq I u v x y) + 4 * τ := by
  rw [scaledDiag_identity ht h]
  have he := mul_le_mul_of_nonneg_left (tensorSq_sum U I u v) (Nat.cast_nonneg I.card)
  linarith only [he, hτ]

end
end Erdos657.Packing
