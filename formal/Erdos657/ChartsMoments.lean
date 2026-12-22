import Erdos657.Derivative

/-!
# From one bounded part of a field image to a normalized chart

The lower moment inequality is homogeneous in the polar direction. This
allows one to use the exceptional point itself as a test direction, and
also to renormalize both coordinates independently.
-/

namespace Erdos657.Charts
open Derivative Finset Rigidity
open scoped Classical

noncomputable section

variable {ι : Type*} {U J H : Finset ι} {X : ι → Vec} {B L M : ℝ}

def InBox (H : Finset ι) (X : ι → Vec) (B : ℝ) : Prop :=
  ∀ i ∈ H, ‖(X i).1‖ ≤ B ∧ ‖(X i).2‖ ≤ B

def Moment (J : Finset ι) (X : ι → Vec) (L : ℝ) : Prop :=
  ∀ (v : Vec) (c : ℂ), J.card * energy v ≤ L * ∑ j ∈ J, ‖polar (X j) v - c‖ ^ 2

theorem Moment.extend (h : Moment J X L) (hL : 0 ≤ L) (hJ : J ⊆ U)
    (hs : U.card ≤ 2 * J.card) : Moment U X (2 * L) := by
  intro v c
  have hc : (U.card : ℝ) ≤ 2 * J.card := by exact_mod_cast hs
  calc
    _ ≤ 2 * J.card * energy v := mul_le_mul_of_nonneg_right hc (energy_nonneg _)
    _ ≤ 2 * (L * ∑ j ∈ J, ‖polar (X j) v - c‖ ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h v c) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hJ
        (fun _ _ _ => sq_nonneg _)) (by positivity)

/-- A point need not be in the box a priori. Its squared distances to a
set of neighbors with lower moment are all represented inside the box. -/
theorem bound_pin (hB : 0 ≤ B) (hL : 0 ≤ L) (box : InBox H X B)
    (hsub : J ⊆ H) (hne : J.Nonempty) (h : Moment J X L) (i : ι)
    (rep : ∀ j ∈ J, ∃ a ∈ H, ∃ b ∈ H, distSq (X i) (X j) = distSq (X a) (X b)) :
    energy (X i) ≤ L * (5 * B ^ 2) ^ 2 := by
  let c := (X i).1 * (X i).2
  have ht (j) (hj : j ∈ J) : ‖polar (X j) (X i) - c‖ ≤ 5 * B ^ 2 := by
    have he : polar (X j) (X i) - c = (X j).1 * (X j).2 - distSq (X i) (X j) := by
      unfold c polar distSq
      ring
    obtain ⟨a,ha,b,hb,hab⟩ := rep j hj
    have hsub' (x y : ℂ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
        ‖x-y‖ ≤ B+B := (norm_sub_le x y).trans (add_le_add hx hy)
    obtain ⟨ha₁,ha₂⟩ := box a ha
    obtain ⟨hb₁,hb₂⟩ := box b hb
    obtain ⟨hj₁,hj₂⟩ := box j (hsub hj)
    rw [he,hab,distSq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ B * B + (B+B) * (B+B) :=
        add_le_add (mul_le_mul hj₁ hj₂ (norm_nonneg _) hB)
          (mul_le_mul (hsub' _ _ ha₁ hb₁) (hsub' _ _ ha₂ hb₂) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hne) : (0 : ℝ) < J.card)
  refine (h (X i) c).trans ?_
  calc
    _ ≤ L * ∑ _j ∈ J, (5 * B ^ 2) ^ 2 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (ht j hj) _) hL
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

private theorem scale_scalar (hM : 0 < M) (hL : 0 < L) (hn : U.Nonempty)
    (x : ι → ℂ) (hx : ∀ i ∈ U, ‖x i‖ ^ 2 ≤ M)
    (hl : (U.card : ℝ) ≤ L * ∑ i ∈ U, ‖x i - mean U x‖ ^ 2) :
    ∃ a b : ℂ, a ≠ 0 ∧ 1 ≤ M * ‖a‖ ^ 2 ∧
      (∑ i ∈ U, (a * x i + b)) = 0 ∧
      (∑ i ∈ U, ‖a * x i + b‖ ^ 2) = U.card ∧
      ∀ i ∈ U, ‖a * x i + b‖ ≤ Real.sqrt L * (Real.sqrt M + Real.sqrt M) := by
  let μ := mean U x
  let S := ∑ i ∈ U, ‖x i - μ‖ ^ 2
  have hu : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hu' : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
  have hs : S ≤ U.card * M := by
    refine (centered_min U x 0).trans ?_
    simp only [sub_zero]
    exact (sum_le_sum hx).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hp : 0 < S := pos_of_mul_pos_right (hu.trans_le hl) hL.le
  let a : ℂ := Real.sqrt (U.card / S : ℝ)
  have he : ‖a‖ ^ 2 = U.card / S := by
    unfold a
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hab : ‖a‖ ≤ Real.sqrt L :=
    (Real.le_sqrt (norm_nonneg _) hL.le).mpr (he.trans_le ((div_le_iff₀ hp).mpr hl))
  have hxb (i) (hi : i ∈ U) : ‖x i‖ ≤ Real.sqrt M :=
    (Real.le_sqrt (norm_nonneg _) hM.le).mpr (hx i hi)
  have hm : ‖μ‖ ≤ Real.sqrt M := by
    unfold μ mean
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hu).mpr
    refine (norm_sum_le _ _).trans ((sum_le_sum hxb).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨a,-(a*μ),?_,?_,?_,?_,?_⟩
  · intro hz
    rw [hz,norm_zero,zero_pow (by decide)] at he
    exact (div_pos hu hp).ne he
  · rw [he,← mul_div_assoc,le_div_iff₀ hp,one_mul,mul_comm M]
    exact hs
  · simp_rw [← sub_eq_add_neg,← mul_sub]
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hμ : (U.card : ℂ) * μ = ∑ j ∈ U, x j := mul_div_cancel₀ _ hu'
    rw [hμ,sub_self,mul_zero]
  · simp_rw [← sub_eq_add_neg,← mul_sub,norm_mul,mul_pow]
    rw [← mul_sum,he]
    exact div_mul_cancel₀ _ hp.ne'
  · intro i hi
    rw [← sub_eq_add_neg,← mul_sub,norm_mul]
    exact mul_le_mul hab ((norm_sub_le _ _).trans (add_le_add (hxb _ hi) hm))
      (norm_nonneg _) (Real.sqrt_nonneg _)

theorem scale_pair (hM : 0 < M) (hL : 0 < L) (hn : U.Nonempty)
    (hx : ∀ i ∈ U, energy (X i) ≤ M) (hl : Moment U X L) :
    ∃ a b : Vec, a.1 * a.2 ≠ 0 ∧ 1 ≤ M * ‖a.1‖ ^ 2 ∧ 1 ≤ M * ‖a.2‖ ^ 2 ∧
      Core.Normalized U (Real.sqrt L * (Real.sqrt M + Real.sqrt M)) (fun i => a * X i + b) := by
  have hs₁ (i) (hi : i ∈ U) : ‖(X i).1‖ ^ 2 ≤ M :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hx i hi)
  have hs₂ (i) (hi : i ∈ U) : ‖(X i).2‖ ^ 2 ≤ M :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hx i hi)
  obtain ⟨a,b,ha,ha',hz₁,hn₁,hb₁⟩ := scale_scalar hM hL hn (fun i => (X i).1) hs₁
    (by simpa [polar,energy] using hl (0,1) (mean U fun i => (X i).1))
  obtain ⟨p,q,hp,hp',hz₂,hn₂,hb₂⟩ := scale_scalar hM hL hn (fun i => (X i).2) hs₂
    (by simpa [polar,energy] using hl (1,0) (mean U fun i => (X i).2))
  exact ⟨(a,p),(b,q),mul_ne_zero ha hp,ha',hp',hz₁,hz₂,hn₁,hn₂,
    fun i hi => ⟨hb₁ i hi,hb₂ i hi⟩⟩

theorem scale_moment (hM : 0 < M) (hl : Moment J X L)
    {a b : Vec} (h₁ : 1 ≤ M * ‖a.1‖ ^ 2) (h₂ : 1 ≤ M * ‖a.2‖ ^ 2) :
    Moment J (fun i => a * X i + b) (M * L) := by
  intro v c
  let w : Vec := (a.2 * v.1, a.1 * v.2)
  have hw : energy v ≤ M * energy w := by
    simp only [energy,w,norm_mul,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖v.2‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖v.1‖)]
  have he (i : ι) : polar (a * X i + b) v - c = polar (X i) w - (c - polar b v) := by
    simp only [polar,w,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
    ring
  simp_rw [he]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg J.card)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hl w _) hM.le)

end
end Erdos657.Charts
