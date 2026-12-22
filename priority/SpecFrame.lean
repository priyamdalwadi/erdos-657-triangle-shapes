import Erdos657.VelocityEnergy

/-!
# Orthogonal systems of velocities

Use the inner product averaged over the chart. A linear functional on
velocities has bounded sum of squared values on any such system.
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ J : Type*} {U : Finset ι} {I : Finset J} {d : ι → ι → Λ}
  {X W : ι → Vec} {V : J → ι → Vec} {R κ τ : ℝ}


def velocityPair (U : Finset ι) (V W : ι → Vec) : ℂ :=
  ∑ x ∈ U, (conj (V x).1 * (W x).1 + conj (V x).2 * (W x).2)

def VelocityFrame (U : Finset ι) (I : Finset J) (V : J → ι → Vec) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, velocityPair U (V i) (V j) = if i = j then (U.card : ℂ) else 0

def superpose (I : Finset J) (V : J → ι → Vec) (a : J → ℂ) (x : ι) : Vec :=
  (∑ i ∈ I, a i * (V i x).1,∑ i ∈ I, a i * (V i x).2)

private theorem selfPair (U : Finset ι) (V : ι → Vec) :
    velocityPair U V V = ((∑ x ∈ U, energy (V x) : ℝ) : ℂ) := by
  simp only [velocityPair,energy,Complex.ofReal_sum,Complex.ofReal_add,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

theorem VelocityFrame.norm (h : VelocityFrame U I V) {i : J} (hi : i ∈ I) :
    ∑ x ∈ U, energy (V i x) = U.card := by
  have e := h i hi i hi
  rw [ite_eq_left rfl,selfPair] at e
  exact_mod_cast e

private theorem rightPair_sum (U : Finset ι) (I : Finset J)
    (W : ι → Vec) (V : J → ι → Vec) (a : J → ℂ) :
    velocityPair U W (superpose I V a) = ∑ i ∈ I, a i * velocityPair U W (V i) := by
  simp only [velocityPair,superpose,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  ring

private theorem leftPair_sum (U : Finset ι) (I : Finset J)
    (W : ι → Vec) (V : J → ι → Vec) (a : J → ℂ) :
    velocityPair U (superpose I V a) W = ∑ i ∈ I, conj (a i) * velocityPair U (V i) W := by
  simp only [velocityPair,superpose,map_sum,map_mul,sum_mul,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  ring

theorem VelocityFrame.superpose_energy (h : VelocityFrame U I V) (a : J → ℂ) :
    (∑ x ∈ U, energy (superpose I V a x)) = U.card * ∑ i ∈ I, ‖a i‖^2 := by
  apply Complex.ofReal_injective
  rw [← selfPair,leftPair_sum,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [rightPair_sum,sum_eq_single_of_mem i hi]
  · rw [h i hi i hi,ite_eq_left rfl,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_natCast]
    ring
  intro j hj ne
  rw [h i hi j hj,ite_eq_right (Ne.symm ne),mul_zero]

theorem VelocityFrame.bessel (h : VelocityFrame U I V) (f : (ι → Vec) → ℂ)
    (linear : ∀ a, f (superpose I V a) = ∑ i ∈ I, a i * f (V i))
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ W, ‖f W‖^2 ≤ B * (∑ x ∈ U, energy (W x))) :
    ∑ i ∈ I, ‖f (V i)‖^2 ≤ B * U.card := by
  let a := fun i => conj (f (V i))
  have b := bound (superpose I V a)
  have e : f (superpose I V a) = ((∑ i ∈ I, ‖f (V i)‖^2 : ℝ) : ℂ) := by
    rw [linear]
    simp only [a,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [e,h.superpose_energy,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  simp only [a,RCLike.norm_conj] at b
  rw [sq,← mul_assoc] at b
  rcases (show 0 ≤ ∑ i ∈ I, ‖f (V i)‖^2 from Finset.sum_nonneg fun i _ => sq_nonneg _).lt_or_eq with he | he
  · exact le_of_mul_le_mul_right b he
  · rw [← he]
    positivity

#print axioms VelocityFrame.bessel

end Erdos657.Velocity
