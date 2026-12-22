import Erdos657.Additive

/-! Converting integer-scale energy gains into the analytic form used in the
entropy argument. Only a small fixed positive power of log n is needed. -/

noncomputable section
namespace Erdos657.Lower
open Finset Real Filter
open scoped Pointwise

theorem dyadic_scale (C r₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, r₀ ≤ r ∧ 2 ^ ((C*r)^100) ≤ n ∧
      log 2 / 2 * (log n) ^ (1/200 : ℝ) / log (log n) ≤ (r : ℝ) * log 2 := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).comp hg
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [hg.eventually_gt_atTop 0, (tendsto_log_atTop.comp hg).eventually_ge_atTop 1,
    hh.eventually_ge_atTop (r₀ : ℝ), hh.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hg).eventually_ge_atTop
      ((C : ℝ)^100 * log 2)] with n hN hL h₀ h₂ hC
  let N := log (n : ℝ)
  let x := N ^ (1/200 : ℝ)
  let r := ⌊x⌋₊
  have hn : 0 < (n : ℝ) := by
    by_contra! hn
    have z := le_antisymm hn (Nat.cast_nonneg n)
    simp [z] at hN
  have hp : 0 < N := hN
  have hx : 2 ≤ x := h₂
  have hlog : 1 ≤ log N := hL
  have ha : (r : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hb : x < (r : ℝ) + 1 := Nat.lt_floor_add_one x
  refine ⟨r,Nat.le_floor h₀,?_,?_⟩
  · have ht : (C : ℝ)^100 * log 2 ≤ N ^ (1/2 : ℝ) := hC
    have hy : x ^ 100 = N ^ (1/2 : ℝ) := by
      unfold x
      rw [← rpow_mul_natCast hp.le]
      norm_num
    have he : N ^ (1/2 : ℝ) * N ^ (1/2 : ℝ) = N := by
      rw [← rpow_add hp, show (1/2:ℝ)+1/2 = 1 by norm_num, rpow_one]
    have hh' : (2 : ℝ)^((C*r)^100) ≤ n := by
      apply (log_le_log_iff (by positivity) hn).mp
      rw [log_pow, Nat.cast_pow, Nat.cast_mul, mul_pow]
      calc
        _ = (C : ℝ)^100 * log 2 * (r : ℝ)^100 := by ring
        _ ≤ N ^ (1/2 : ℝ) * x^100 :=
          mul_le_mul ht (pow_le_pow_left₀ (Nat.cast_nonneg r) ha 100)
            (pow_nonneg (Nat.cast_nonneg r) 100) (rpow_nonneg hp.le _)
        _ = N := by rw [hy, he]
    exact_mod_cast hh'
  · apply le_trans (div_le_self (by positivity) hlog)
    change log 2 / 2 * x ≤ _
    linarith only [mul_le_mul_of_nonneg_right (show x / 2 ≤ (r : ℝ) by linarith) hl.le]

def DyadicEnergy : Prop :=
  ∃ C r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    2 ^ ((C*r)^100) ≤ U.card → NoProgression U →
      2 ^ r * addEnergy U U ≤ U.card ^ 3

theorem progression_of_dyadic (h : DyadicEnergy) : ProgressionEnergy := by
  obtain ⟨C,r₀,h⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (dyadic_scale C r₀)
  refine ⟨log 2 / 2,half_pos (log_pos (by norm_num)),m,?_⟩
  intro K U hn hp
  obtain ⟨r,hr,hs,hg⟩ := hm _ hn
  have hc : (2 : ℝ)^r * (addEnergy U U : ℝ) ≤ U.card ^ 3 := by
    exact_mod_cast h r hr K U hs hp
  have ht : exp (gain (log 2 / 2) (log U.card)) ≤ (2 : ℝ)^r := by
    have hh := exp_le_exp.mpr hg
    rw [← log_pow, exp_log (by positivity)] at hh
    exact hh
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans hc

end Erdos657.Lower
