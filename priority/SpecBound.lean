import SpecTrace

/-!
# Uniform bound on the number of orthogonal approximate velocities

Only the second orthogonality constraint is needed for coercivity.
The count applies as soon as each mode retains sufficient energy
under projection onto the class averages.
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ J : Type*} {U : Finset ι} {I : Finset J} {d : ι → ι → Λ}
  {X W : ι → Vec} {V : J → ι → Vec} {R κ τ : ℝ}

variable {D : Finset Λ} {C : ℝ}

theorem VelocityFrame.count_projected (h : VelocityFrame U I V) (hn : U.Nonempty)
    (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (size : (D.card : ℝ) ≤ C * U.card)
    (lower : ∀ i ∈ I, κ * (U.card : ℝ)^2 ≤ projectedEnergy U D d X (V i)) :
    I.card * κ ≤ 32 * C * R^2 := by
  have hn' : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
  calc
    _ = ∑ _i ∈ I, κ * (U.card : ℝ)^2 := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := sum_le_sum lower
    _ ≤ _ := h.trace_le hx pin symm D
    _ ≤ C * U.card * (32 * R^2 * U.card) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

theorem VelocityFrame.count_defect (h : VelocityFrame U I V) (hn : U.Nonempty)
    (hx : Core.Normalized U R X) (hc : Coercive U U X κ)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (size : (D.card : ℝ) ≤ C * U.card) (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D)
    (cent : ∀ i ∈ I, Centered U (V i))
    (ortho : ∀ i ∈ I, corr U (fun x => (X x).2) (fun x => (V i x).2) = 0)
    (ht : τ^2 ≤ 2*κ) (small : ∀ i ∈ I, Defect U d X (V i) τ) :
    I.card * κ ≤ 32 * C * R^2 := by
  apply h.count_projected hn hx pin symm size
  intro i hi
  have a := variation_coercive (X := X) ⟨hx.1,hx.2.1⟩ (cent i hi) hc (ortho i hi)
  rw [h.norm hi] at a
  have b := energy_le_projected labels (small i hi)
  linarith only [a,b,mul_le_mul_of_nonneg_left ht (sq_nonneg (U.card : ℝ))]

#print axioms VelocityFrame.count_projected
#print axioms VelocityFrame.count_defect

end Erdos657.Velocity
