import FluxFinish

/-!
# Removing one comparison at a time

Each step can use any one comparison and any gauge correction.
The squared comparison coefficient is charged to the energy drop.
No separate bound on the sum of the coefficients is needed.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k : ℕ}

def power (U : Finset ι) (H : ι → Vec) := ∑ x ∈ U, energy (H x)

theorem power_nonneg (U : Finset ι) (H : ι → Vec) : 0 ≤ power U H :=
  sum_nonneg fun _ _ => energy_nonneg _

def Step (U : Finset ι) (d : ι → ι → Λ) (X H G : ι → Vec) : Prop :=
  ∃ p ∈ comparisons U d, ∃ (a b : Vec) (c : ℂ),
    G = H - gauge X a b - c • (edge X p.1 - edge X p.2) ∧
    power U G + ‖c‖^2 ≤ power U H

inductive Steps (U : Finset ι) (d : ι → ι → Λ) (X H : ι → Vec) :
    ℕ → (ι → Vec) → Prop where
  | zero : Steps U d X H 0 H
  | next {k G J} : Steps U d X H k G → Step U d X G J → Steps U d X H (k+1) J

theorem Step.control (s : Step U d X H G) (hv : Centered U V)
    (ho : Orthogonal U X V) (sv : Defect U d X V τ) :
    ∃ a : ℝ, 0 ≤ a ∧ power U G + a^2 ≤ power U H ∧
      ‖eval U H V‖ ≤ ‖eval U G V‖ + a * τ := by
  obtain ⟨p,hp,a,b,c,rfl,drop⟩ := s
  obtain ⟨hm,e⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  refine ⟨‖c‖,norm_nonneg _,drop,?_⟩
  rw [eval_sub,eval_sub,eval_gauge hv ho,sub_zero,eval_smul,eval_sub,
    eval_edge h₁,eval_edge h₂]
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hz,hw⟩ := mem_product.mp h₂
  have bnd := norm_sub_le (eval U H V -
    c * (variation X V p.1.1 p.1.2 - variation X V p.2.1 p.2.2))
    (-(c * (variation X V p.1.1 p.1.2 - variation X V p.2.1 p.2.2)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul] at bnd
  exact bnd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sv _ hx _ hy _ hz _ hw e) (norm_nonneg _)))

theorem Steps.control (s : Steps U d X H k G) (hv : Centered U V)
    (ho : Orthogonal U X V) (sv : Defect U d X V τ) :
    power U G ≤ power U H ∧ ∃ a : ℝ, 0 ≤ a ∧ a^2 ≤ k * (power U H - power U G) ∧
      ‖eval U H V‖ ≤ ‖eval U G V‖ + a * τ := by
  induction s with
  | zero => exact ⟨le_rfl,0,by simp⟩
  | @next k G J _ step ih =>
    obtain ⟨le,a,pa,aa,ba⟩ := ih
    obtain ⟨b,pb,bb,bb'⟩ := step.control hv ho sv
    refine ⟨by linarith only [le,bb,sq_nonneg b],a+b,add_nonneg pa pb,?_,?_⟩
    · push_cast
      by_cases z : k = 0
      · subst k
        simp only [Nat.cast_zero,zero_mul,zero_add] at aa ⊢
        have e : a = 0 := by nlinarith only [aa]
        rw [e,zero_add]
        linarith only [le,bb]
      have pk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
      apply le_of_mul_le_mul_left _ pk
      linarith only [sq_nonneg (a - k*b),mul_le_mul_of_nonneg_left aa (by positivity : 0 ≤ (k:ℝ)+1),
        mul_le_mul_of_nonneg_left bb (by positivity : 0 ≤ (k:ℝ)*(k+1))]
    · linarith only [ba,bb']

theorem Steps.bound (s : Steps U d X H k G) (hn : U.Nonempty) (hv : Centered U V)
    (ho : Orthogonal U X V) (one : meanEnergy U V = 1) (sv : Defect U d X V τ) :
    ‖eval U H V‖^2 ≤ 2 * U.card * power U G + 2 * τ^2 * k * power U H := by
  obtain ⟨_,a,_,aa,b⟩ := s.control hv ho sv
  have h := eval_sq U G V
  rw [(div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne' :
    (U.card : ℝ) ≠ 0)).mp one] at h
  have hc : a^2 ≤ k * power U H := aa.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (power_nonneg U G)) (by positivity))
  change ‖eval U G V‖^2 ≤ power U G * _ at h
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  linarith only [h,sq_nonneg (‖eval U G V‖ - a * τ),
    mul_le_mul_of_nonneg_right hc (sq_nonneg τ)]

#print axioms Steps.bound

end Erdos657.Velocity.Flux
