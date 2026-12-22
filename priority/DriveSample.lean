import DriveFinish

/-!
# Uniform sampling of linear tests on a finite Euclidean space

The number of samples depends only on the requested error and a
bound for the lengths of the input vectors.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {A : Λ → ι → ℂ} {b : ℝ}

def dot (U : Finset ι) (x y : ι → ℂ) := ∑ i ∈ U, x i * y i
def sizeSq (U : Finset ι) (x : ι → ℂ) := ∑ i ∈ U, ‖x i‖^2

theorem dot_sq_bound (U : Finset ι) (x y : ι → ℂ) :
    (dot U x y).re^2 ≤ sizeSq U x * sizeSq U y := by
  have h := (Complex.abs_re_le_norm (dot U x y)).trans (norm_sum_le _ _)
  simp only [norm_mul] at h
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (sum_mul_sq_le_sq_mul_sq U (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem choose_balanced (hd : D.Nonempty) (bound : ∀ r ∈ D, sizeSq U (A r) ≤ b)
    (H : ι → ℂ) :
    ∃ r ∈ D, sizeSq U (H + ((∑ s ∈ D, A s) - (D.card : ℂ) • A r)) ≤
      sizeSq U H + 4 * (D.card : ℝ)^2 * b := by
  let F := fun s => (dot U (A s) (fun i => conj (H i))).re
  obtain ⟨r,hr,top⟩ := exists_max_image D F hd
  let G := ∑ s ∈ D, A s
  have cross : (dot U (G - (D.card : ℂ) • A r) (fun i => conj (H i))).re ≤ 0 := by
    have e : dot U (G - (D.card : ℂ) • A r) (fun i => conj (H i)) =
        ∑ s ∈ D, (dot U (A s) (fun i => conj (H i)) -
          dot U (A r) (fun i => conj (H i))) := by
      simp only [dot,G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        sub_mul,sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_assoc,← mul_sum]
      rw [sum_comm]
    rw [e,Complex.re_sum]
    exact sum_nonpos fun s hs => by rw [Complex.sub_re]; exact sub_nonpos.mpr (top s hs)
  have hs : sizeSq U G ≤ (D.card : ℝ)^2 * b := by
    have aux (i : ι) : ‖G i‖^2 ≤ D.card * ∑ s ∈ D, ‖A s i‖^2 := by
      have t := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun s => ‖A s i‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at t
      unfold G
      rw [Finset.sum_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans t
    refine (sum_le_sum (s := U) fun i _ => aux i).trans ?_
    rw [← mul_sum,sum_comm,sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [sizeSq,nsmul_eq_mul] using sum_le_card_nsmul D (fun s => sizeSq U (A s)) b bound
  let J := G - (D.card : ℂ) • A r
  have hj : sizeSq U J ≤ 4 * (D.card : ℝ)^2 * b := by
    have aux (i : ι) : ‖J i‖^2 ≤ 2*‖G i‖^2 + 2*(D.card : ℝ)^2*‖A r i‖^2 := by
      change ‖G i - (D.card : ℂ) * A r i‖^2 ≤ _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans ?_
      rw [norm_mul,Complex.norm_natCast]
      linarith only [sq_nonneg (‖G i‖ - D.card * ‖A r i‖)]
    refine (sum_le_sum (s := U) fun i _ => aux i).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change 2 * sizeSq U G + 2 * (D.card : ℝ)^2 * sizeSq U (A r) ≤ _
    linarith only [hs,mul_le_mul_of_nonneg_left (bound r hr) (sq_nonneg (D.card : ℝ))]
  have add : sizeSq U (H+J) = sizeSq U H + sizeSq U J +
      2 * (dot U J (fun i => conj (H i))).re := by
    simp only [sizeSq,dot,Pi.add_apply,Complex.re_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm (H i),Complex.sq_norm,Complex.normSq_add,Complex.sq_norm,Complex.sq_norm]
    ring
  change (dot U J (fun i => conj (H i))).re ≤ 0 at cross
  exact ⟨r,hr,add.le.trans (by linarith only [cross,hj])⟩

#print axioms choose_balanced

end Erdos657.Velocity.Flux
