import DriveUniform

/-!
# Sampling all class averages simultaneously

Each label gives one matrix of rank at most one, with squared
Frobenius norm at most (32 R²)² regardless of the multiplicity.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


def flat (H : ι → Vec) (p : ι × Bool) := if p.2 then (H p.1).1 else (H p.1).2

def both (U : Finset ι) := U ×ˢ (univ : Finset Bool)

theorem flat_power (U : Finset ι) (H : ι → Vec) :
    sizeSq (both U) (flat H) = power U H := by
  simp only [sizeSq,both,sum_product,Fintype.sum_bool,flat,ite_true,Bool.false_eq_true,
    ite_false,power,energy]

theorem flat_eval (U : Finset ι) (H V : ι → Vec) :
    dot (both U) (flat H) (flat V) = eval U H V := by
  simp only [dot,both,sum_product,Fintype.sum_bool,flat,ite_true,Bool.false_eq_true,
    ite_false,eval]

def outer (x : ι → ℂ) (p : ι × ι) := x p.1 * conj (x p.2)

theorem outer_size (U : Finset ι) (x : ι → ℂ) :
    sizeSq (U ×ˢ U) (outer x) = sizeSq U x ^ 2 := by
  rw [sq (sizeSq U x)]
  simp only [sizeSq,outer,sum_product,norm_mul,RCLike.norm_conj,mul_pow,← mul_sum,← sum_mul]

theorem outer_eval (U : Finset ι) (x y : ι → ℂ) :
    dot (U ×ˢ U) (outer x) (outer y) = ((‖dot U x y‖^2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [dot,outer,sum_product,map_sum,map_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def matrix (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (r : Λ)
    (p : (ι × Bool) × (ι × Bool)) :=
  outer (flat (load U d X r)) p / (fiber U d r).card

theorem matrix_eval (U : Finset ι) (d : ι → ι → Λ) (X V : ι → Vec) (r : Λ) :
    (dot (both U ×ˢ both U) (matrix U d X r) (outer (flat V))).re =
      ‖classSum U d r X V‖^2 / (fiber U d r).card := by
  have e : dot (both U ×ˢ both U) (matrix U d X r) (outer (flat V)) =
      dot (both U ×ˢ both U) (outer (flat (load U d X r))) (outer (flat V)) /
        (fiber U d r).card := by simp only [dot,matrix,div_mul_eq_mul_div,← sum_div]
  rw [e,outer_eval,flat_eval,eval_load,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]

theorem matrix_bound (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x) (r : Λ) :
    sizeSq (both U ×ˢ both U) (matrix U d X r) ≤ (32*R^2)^2 := by
  have e : sizeSq (both U ×ˢ both U) (matrix U d X r) =
      sizeSq (both U ×ˢ both U) (outer (flat (load U d X r))) / ((fiber U d r).card : ℝ)^2 := by
    simp only [sizeSq,matrix,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [e,outer_size,flat_power,← div_pow]
  apply pow_le_pow_left₀ (div_nonneg (power_nonneg _ _) (by positivity)) _ 2
  rcases (fiber U d r).eq_empty_or_nonempty with eq|pos
  · rw [eq,card_empty,Nat.cast_zero,div_zero]
    positivity
  exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr pos))).mpr (load_bound hx pin symm r)

#print axioms matrix_bound
#print axioms matrix_eval

end Erdos657.Velocity.Flux
