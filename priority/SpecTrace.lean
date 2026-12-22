import SpecClass
import SpecMoment

/-!
# Energy of the projection onto label classes

The class averages define an orthogonal projection of edge fields.
Its composition with the variation map has uniformly bounded squared
Hilbert-Schmidt norm for a linear number of labels, after dividing by
the size of the ordered square.
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ J : Type*} {U : Finset ι} {I : Finset J} {d : ι → ι → Λ}
  {X W : ι → Vec} {V : J → ι → Vec} {R κ τ : ℝ}

variable {D : Finset Λ}

def projectedEnergy (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (X W : ι → Vec) : ℝ :=
  ∑ r ∈ D, ‖classSum U d r X W‖^2 / (fiber U d r).card

theorem VelocityFrame.trace_le (h : VelocityFrame U I V) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (D : Finset Λ) :
    ∑ i ∈ I, projectedEnergy U D d X (V i) ≤ D.card * (32 * R^2 * U.card) := by
  unfold projectedEnergy
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_div]
  rcases (fiber U d r).eq_empty_or_nonempty with e | e
  · rw [e,card_empty,Nat.cast_zero,div_zero]
    positivity
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr e) : 0 < ((fiber U d r).card : ℝ))).mpr
    exact (h.class_bessel hx pin symm r).trans_eq (by ring)

theorem energy_le_projected (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D)
    (h : Defect U d X W τ) :
    edgeEnergy U (variation X W) ≤
      projectedEnergy U D d X W + (U.card : ℝ)^2 * (τ^2/2) := by
  have maps : Set.MapsTo (fun p : ι × ι => d p.1 p.2) (U ×ˢ U : Finset (ι × ι)) D := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact labels _ hx _ hy
  have count : (U.card : ℝ)^2 = ∑ r ∈ D, ((fiber U d r).card : ℝ) := by
    unfold fiber
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise maps,card_product,Nat.cast_mul,sq]
  have edges : edgeEnergy U (variation X W) =
      ∑ r ∈ D, ∑ p ∈ fiber U d r, ‖variation X W p.1 p.2‖^2 := by
    unfold fiber
    rw [sum_fiberwise_of_maps_to maps,sum_product]
    rfl
  rw [edges,count,projectedEnergy,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rcases (fiber U d r).eq_empty_or_nonempty with e | e
  · simp [e]
  have pos : 0 < ((fiber U d r).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr e)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_div_cancel₀ _ pos.ne']
  unfold classSum
  exact (class_defect h r).trans_eq (by ring)

#print axioms VelocityFrame.trace_le
#print axioms energy_le_projected

end Erdos657.Velocity
