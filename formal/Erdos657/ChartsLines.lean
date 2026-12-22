import Erdos657.ChartsMoments

/-!
# Reducing covariance to the exclusion of one complex graph

Both coordinates must be spread before testing for an affine graph. The
graph test uses only one point outside a tube. Applying it after small
deletions gives an averaged estimate, then polarization yields the full
two-dimensional complex covariance.
-/

namespace Erdos657.Charts
open Finset Derivative
open scoped Classical

variable {ι : Type*} {J H : Finset ι} {X : ι → Vec} {B L : ℝ}

/-- Both separate variances are bounded below by the reciprocal of B. -/
def Axes (J : Finset ι) (X : ι → Vec) (B : ℝ) : Prop :=
  ∀ c : ℂ, ((J.card : ℝ) ≤ B * ∑ i ∈ J, ‖(X i).1 - c‖ ^ 2) ∧
    ((J.card : ℝ) ≤ B * ∑ i ∈ J, ‖(X i).2 - c‖ ^ 2)

private theorem polar_first (hL : 0 ≤ L)
    (hg : ∀ a b : ℂ, (J.card : ℝ) ≤ L * ∑ i ∈ J, ‖(X i).2 - a * (X i).1 - b‖ ^ 2)
    (v : Vec) (c : ℂ) :
    J.card * ‖v.1‖ ^ 2 ≤ L * ∑ i ∈ J, ‖polar (X i) v - c‖ ^ 2 := by
  by_cases h : v.1 = 0
  · rw [h,norm_zero,zero_pow (by decide),mul_zero]
    exact mul_nonneg hL (sum_nonneg fun _ _ => sq_nonneg _)
  let a := -v.2 / v.1
  let b := c / v.1
  have he (i : ι) : polar (X i) v - c = ((X i).2 - a * (X i).1 - b) * v.1 := by
    unfold a b polar
    field_simp
    ring
  simp_rw [he,norm_mul,mul_pow]
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg a b) (sq_nonneg _)

private theorem polar_second (hB : 0 ≤ B) (hb : InBox J X B) (hax : Axes J X B)
    (v : Vec) (c : ℂ) :
    J.card * ‖v.2‖ ^ 2 ≤ B * (2 * (∑ i ∈ J, ‖polar (X i) v - c‖ ^ 2) +
      2 * B ^ 2 * (J.card * ‖v.1‖ ^ 2)) := by
  by_cases h : v.2 = 0
  · rw [h,norm_zero,zero_pow (by decide),mul_zero]
    positivity
  have ht (i : ι) (hi : i ∈ J) :
      ‖(X i).1 - c / v.2‖ ^ 2 * ‖v.2‖ ^ 2 ≤
        2 * ‖polar (X i) v - c‖ ^ 2 + 2 * B ^ 2 * ‖v.1‖ ^ 2 := by
    have he : ((X i).1 - c / v.2) * v.2 = (polar (X i) v - c) - (X i).2 * v.1 := by
      rw [sub_mul,div_mul_cancel₀ _ h]
      unfold polar
      ring
    rw [← mul_pow,← norm_mul,he]
    have ht' := norm_sub_le (polar (X i) v - c) ((X i).2 * v.1)
    rw [norm_mul] at ht'
    refine (pow_le_pow_left₀ (norm_nonneg _) (ht'.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hb i hi).2 (norm_nonneg _)))) 2).trans ?_
    nlinarith only [sq_nonneg (‖polar (X i) v - c‖ - B * ‖v.1‖)]
  refine (mul_le_mul_of_nonneg_right (hax (c / v.2)).1 (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [sum_mul]
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

noncomputable def factor (B L : ℝ) := L + B * (2 + 2 * B ^ 2 * L)

theorem moment_of_graph (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : InBox J X B) (hax : Axes J X B)
    (hg : ∀ a b : ℂ, (J.card : ℝ) ≤ L * ∑ i ∈ J, ‖(X i).2 - a * (X i).1 - b‖ ^ 2) :
    Moment J X (factor B L) := by
  intro v c
  have h₁ := polar_first hL hg v c
  have h₂ := polar_second hB hb hax v c
  unfold factor energy
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * B ^ 3)]

variable [Fintype ι] [DecidableEq ι]

theorem average_of_outside {k K : ℕ} (hk : k ≤ K)
    (hs : 2 * k * Jᶜ.card ≤ Fintype.card ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (h : ∀ W ⊆ J, k * Wᶜ.card ≤ Fintype.card ι → ∃ i ∈ W, 1 ≤ f i) :
    (J.card : ℝ) ≤ (2 * K : ℝ) * ∑ i ∈ J, f i := by
  let W := J.filter fun i => f i < 1
  let T := J.filter fun i => ¬f i < 1
  have hw : Fintype.card ι < k * Wᶜ.card := by
    by_contra! hbad
    obtain ⟨i,hi,he⟩ := h W (filter_subset _ _) hbad
    exact (mem_filter.mp hi).2.not_ge he
  have he : Wᶜ.card = Jᶜ.card + T.card := by
    have hs' : W.card + T.card = J.card := card_filter_add_card_filter_not _
    have := card_le_univ J
    rw [card_compl,card_compl]
    omega
  rw [he,mul_add] at hw
  have hc : J.card ≤ 2 * K * T.card := by
    rw [mul_assoc] at hs ⊢
    have hle := Nat.mul_le_mul_right T.card hk
    have := card_le_univ J
    omega
  have hl : (T.card : ℝ) ≤ ∑ i ∈ J, f i := by
    calc
      _ = ∑ _i ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ T, f i := sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i
  exact (show (J.card : ℝ) ≤ 2 * K * (T.card : ℝ) by exact_mod_cast hc).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

end Erdos657.Charts
