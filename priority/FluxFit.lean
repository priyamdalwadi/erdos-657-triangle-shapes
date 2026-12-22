import FluxDual

/-!
# Subtracting comparisons from a class functional

Each class load can be modified by four gauge loads for free and
any linear combination of comparison rows at a cost controlled
by the sum of the absolute coefficients.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}


abbrev Test (ι : Type*) := (ι × ι) × (ι × ι)

def comparisons (U : Finset ι) (d : ι → ι → Λ) :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun p => d p.1.1 p.1.2 = d p.2.1 p.2.2

def combine (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (w : Test ι → ℂ) :=
  ∑ p ∈ comparisons U d, w p • (edge X p.1 - edge X p.2)

def fee (U : Finset ι) (d : ι → ι → Λ) (w : Test ι → ℂ) : ℝ :=
  ∑ p ∈ comparisons U d, ‖w p‖

def leftover (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (r : Λ)
    (a b : Vec) (w : Test ι → ℂ) :=
  load U d X r - gauge X a b - combine U d X w

def cost (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (w : Λ → Test ι → ℂ) : ℝ :=
  ∑ r ∈ D, (fee U d (w r))^2 / (fiber U d r).card

def loss (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (X : ι → Vec) (a b : Λ → Vec) (w : Λ → Test ι → ℂ) : ℝ :=
  ∑ r ∈ D, (∑ x ∈ U, energy (leftover U d X r (a r) (b r) (w r) x)) / (fiber U d r).card

def Certificate (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (X : ι → Vec) (κ B : ℝ) : Prop :=
  ∃ (a b : Λ → Vec) (w : Λ → Test ι → ℂ),
    loss U D d X a b w ≤ (κ/4) * U.card ∧ cost U D d w ≤ B * (U.card : ℝ)^2

theorem combine_bound (sv : Defect U d X V τ) (w : Test ι → ℂ) :
    ‖eval U (combine U d X w) V‖ ≤ fee U d w * τ := by
  rw [combine,eval_sum,fee,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hm,e⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  rw [eval_smul,eval_sub,eval_edge h₁,eval_edge h₂,norm_mul]
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hz,hw⟩ := mem_product.mp h₂
  exact mul_le_mul_of_nonneg_left (sv _ hx _ hy _ hz _ hw e) (norm_nonneg _)

theorem local_bound (hn : U.Nonempty) (hv : Centered U V) (ho : Orthogonal U X V)
    (one : meanEnergy U V = 1) (sv : Defect U d X V τ) (r : Λ)
    (a b : Vec) (w : Test ι → ℂ) :
    ‖classSum U d r X V‖^2 ≤
      (2 * U.card) * (∑ x ∈ U, energy (leftover U d X r a b w x)) + 2 * τ^2 * fee U d w ^ 2 := by
  have eq : classSum U d r X V =
      eval U (leftover U d X r a b w) V + eval U (combine U d X w) V := by
    rw [leftover,eval_sub,eval_sub,eval_gauge hv ho,sub_zero,sub_add_cancel,eval_load]
  have low := eval_sq U (leftover U d X r a b w) V
  rw [(div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne' :
    (U.card : ℝ) ≠ 0)).mp one] at low
  have hi := pow_le_pow_left₀ (norm_nonneg _) (combine_bound sv w) 2
  rw [eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [low,hi,sq_nonneg (‖eval U (leftover U d X r a b w) V‖ -
    ‖eval U (combine U d X w) V‖)]

theorem projected_bound (hn : U.Nonempty) (hv : Centered U V) (ho : Orthogonal U X V)
    (one : meanEnergy U V = 1) (sv : Defect U d X V τ) (a b : Λ → Vec) (w : Λ → Test ι → ℂ) :
    projectedEnergy U D d X V ≤ 2 * U.card * loss U D d X a b w + 2 * τ^2 * cost U D d w := by
  rw [projectedEnergy,loss,cost,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (local_bound hn hv ho one sv r _ _ _) (by positivity)

#print axioms projected_bound

end Erdos657.Velocity.Flux
