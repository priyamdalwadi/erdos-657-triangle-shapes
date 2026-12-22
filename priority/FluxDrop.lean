import FluxUniform

/-!
# An explicit one-row descent

No lower bound on the size of the comparison row is needed. The
regularizing term one in the denominator pays for the coefficient.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H : ι → Vec}

def adj (H : ι → Vec) (x : ι) : Vec := (conj (H x).1,conj (H x).2)

theorem power_sub (U : Finset ι) (H A : ι → Vec) (c : ℂ) :
    power U (H - c • A) =
      power U H + ‖c‖^2 * power U A - 2 * (c * eval U A (adj H)).re := by
  rw [power,power,power,eval,mul_sum,mul_sum,Complex.re_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,energy,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,adj]
  have eq (a b : ℂ) : ‖a - c*b‖^2 =
      ‖a‖^2 + ‖c‖^2 * ‖b‖^2 - 2 * (c*b * conj a).re := by
    rw [norm_sub_rev,← mul_pow,← norm_mul,Complex.sq_norm,Complex.normSq_sub]
    simp only [Complex.sq_norm]
    ring
  rw [eq,eq,mul_add c,← mul_assoc,← mul_assoc,Complex.add_re]
  ring

theorem correct (U : Finset ι) (H A : ι → Vec) :
    ∃ c : ℂ, power U (H-c • A) + ‖c‖^2 +
      ‖eval U A (adj H)‖^2 / (power U A + 1) = power U H := by
  let t := power U A + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (power_nonneg U A) zero_lt_one
  let e := eval U A (adj H)
  let c := conj e / (t : ℂ)
  refine ⟨c,?_⟩
  have h₁ : ‖c‖ = ‖e‖ / t := by
    unfold c
    rw [norm_div,RCLike.norm_conj,
      Complex.norm_real,Real.norm_of_nonneg ht.le]
  have h₂ : (c * e).re = ‖e‖^2 / t := by
    change (conj e / (t : ℂ) * e).re = _
    rw [div_mul_eq_mul_div,mul_comm (conj e),Complex.mul_conj,← Complex.ofReal_div,
      Complex.ofReal_re,Complex.sq_norm]
  rw [power_sub]
  change power U H + ‖c‖^2 * power U A - 2 * (c * e).re + ‖c‖^2 + ‖e‖^2 / t = _
  rw [h₁,h₂,show power U A = t-1 by unfold t; ring]
  field_simp
  ring

def improvement (U : Finset ι) (X H : ι → Vec) (p : Test ι) :=
  ‖eval U (edge X p.1 - edge X p.2) (adj H)‖^2 /
    (power U (edge X p.1 - edge X p.2) + 1)

theorem corrected_step (X H : ι → Vec) {p : Test ι} (hp : p ∈ comparisons U d) :
    ∃ G, Step U d X H G ∧ power U G + improvement U X H p ≤ power U H := by
  obtain ⟨c,e⟩ := correct U H (edge X p.1 - edge X p.2)
  have pos : 0 ≤ improvement U X H p := div_nonneg (sq_nonneg _)
    (add_nonneg (power_nonneg _ _) zero_le_one)
  change _ + improvement U X H p = _ at e
  have zero : gauge X 0 0 = 0 := by funext x; simp [gauge]
  refine ⟨H-c • (edge X p.1 - edge X p.2),⟨p,hp,0,0,c,by rw [zero,sub_zero],?_⟩,?_⟩
  · linarith only [pos,e]
  · linarith only [sq_nonneg ‖c‖,e]

#print axioms corrected_step

end Erdos657.Velocity.Flux
