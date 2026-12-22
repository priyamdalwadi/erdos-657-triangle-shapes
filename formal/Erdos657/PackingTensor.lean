import Erdos657.PackingExtraction

/-!
# Rank-two tensor and product estimates

There is no lower bound on a single coordinate variance here. The identity
with three sites controls an unsymmetrized product even in that case.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical ComplexConjugate
noncomputable section

variable {ι J : Type*}

def size (U : Finset ι) (u : ι → ℂ) := ∑ x ∈ U, ‖u x‖

def tensor (u v : ι → ℂ) (x y : ι) : ℂ := u x * v y + v x * u y

def interaction (U : Finset ι) (u v : ι → ℂ) :=
  ∑ x ∈ U, ∑ y ∈ U, ‖tensor u v x y‖

theorem tensor_three (u v : ι → ℂ) (x y z : ι) :
    2 * ‖u x‖ * ‖v y‖ * ‖u z‖ ≤ ‖tensor u v x y‖ * ‖u z‖ +
      ‖tensor u v y z‖ * ‖u x‖ + ‖tensor u v x z‖ * ‖u y‖ := by
  have h : (2 : ℂ) * u x * v y * u z =
      tensor u v x y * u z + tensor u v y z * u x - tensor u v x z * u y := by
    unfold tensor
    ring
  have hn := (norm_sub_le (tensor u v x y * u z + tensor u v y z * u x)
    (tensor u v x z * u y)).trans (add_le_add_left (norm_add_le _ _) _)
  rw [← h] at hn
  simpa only [norm_mul, Complex.norm_two] using hn

theorem product_bound (U : Finset ι) (u v : ι → ℂ) :
    2 * size U u * size U v ≤ 3 * interaction U u v := by
  by_cases h : size U u = 0
  · rw [h, mul_zero, zero_mul]
    unfold interaction
    positivity
  have hp : 0 < size U u := lt_of_le_of_ne (by unfold size; positivity) (Ne.symm h)
  apply le_of_mul_le_mul_right _ hp
  have key := sum_le_sum (s := U) fun x _ => sum_le_sum (s := U) fun y _ =>
    sum_le_sum (s := U) fun z _ => tensor_three u v x y z
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at key
  unfold interaction size
  linarith only [key]

end
end Erdos657.Packing
