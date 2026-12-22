import Erdos657.Circle

/-!
# Applying the finite crossed-match count at the two bin scales

We use the smaller bin as the first endpoint set. A single ceiling bounds
its cardinality and the circle multiplicities of the second endpoint set.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Incidence Filter

variable {K : Subfield ℝ} {P U : Finset (Plane K)}

private def threshold : ℝ := 8134944 * 2 * 12 * 8 * exp 5

private theorem log_scale {A : Finset (Plane K)} (ha : A.Nonempty)
    {N i : ℝ} (hN : 1 ≤ N) (hi : i ≤ 2 * N) (hs : (A.card : ℝ) ≤ exp (i + 1)) :
    ((Nat.log 2 (2 * A.card) : ℝ) + 1) ≤ 8 * N := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have h₁ := Real.natLog_le_logb (2 * A.card) 2
  rw [Real.logb, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hp.ne'] at h₁
  have h₂ := log_le_log hp hs
  rw [log_exp] at h₂
  have hb : 1 / 2 ≤ log 2 := by
    have t := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at t
    linarith
  have hh := (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp h₁
  have hup : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases h : (1 : ℝ) ≤ (Nat.log 2 (2 * A.card) : ℝ)
  · linarith only [hh, hi, h₂, hN, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]
  · linarith

private theorem scales {x y a b : ℝ} (hxy : x ≤ y)
    (hb : 0 ≤ b) (ha' : a ≤ exp (x+1)) (hb' : b ≤ exp (y+1)) :
    a ≤ exp ((x+y)/2+3) ∧ a*b ≤ exp (x+y+2) ∧ a*b ≤ exp ((x+y)/2+3) ^ 2 := by
  have hab := mul_le_mul ha' hb' hb (exp_pos _).le
  rw [← exp_add] at hab
  refine ⟨ha'.trans (exp_le_exp.mpr (by linarith)), hab.trans_eq ?_, hab.trans ?_⟩
  · ring_nf
  · rw [sq, ← exp_add, exp_le_exp]
    linarith

private theorem final_scale {N x y : ℝ} (hN : 1 ≤ N) (hl : threshold ≤ N) :
    8134944 * (2 * exp (x+y+2)) * (12 * exp ((x+y)/2+3)) * (8 * N)
      ≤ exp (3 / 2 * (x+y) + 2 * log N) := by
  have h : 0 < N := by linarith
  have hd : exp (x+y+2) * exp ((x+y)/2+3) = exp (3/2 * (x+y)) * exp 5 := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ = 8134944 * 2 * 12 * 8 * N * (exp (x+y+2) * exp ((x+y)/2+3)) := by ring
    _ = exp (3/2 * (x+y)) * (threshold * N) := by rw [hd]; unfold threshold; ring
    _ ≤ exp (3/2 * (x+y)) * (N * N) := by gcongr
    _ = _ := by rw [exp_add, two_mul, exp_add, exp_log h]

private theorem ordered_band_bound (two : TwoCircles) (cross : CrossedCount)
    (hu : U ⊆ P) (hne : U.Nonempty) (hN : 1 ≤ log P.card) (hl : threshold ≤ log P.card)
    {i j : ℕ} (hi : i ∈ bounds P) (hij : i ≤ j) :
    mixed P (band P U i) (band P U j) ≤
      exp (3 / 2 * ((i : ℝ) + j) + 2 * log (log P.card)) := by
  by_cases hi' : (band P U i).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hi']
    simp [mixed,edges, (exp_pos _).le]
  by_cases hj' : (band P U j).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hj']
    simp [mixed,edges, (exp_pos _).le]
  let A := band P U i
  let B := band P U j
  let R := exp (((i : ℝ) + j)/2 + 3)
  let b := ⌈R⌉₊
  have hr : 1 ≤ R := one_le_exp_iff.mpr (by positivity)
  have hb : R ≤ (b : ℝ) := Nat.le_ceil _
  have hbb : 6 * (b : ℝ) ≤ 12 * R := by
    have h : (b : ℝ) < R + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith only [hr, h]
  obtain ⟨ha,hprod,hsq⟩ := scales (Nat.cast_le.mpr hij : (i : ℝ) ≤ j)
    (Nat.cast_nonneg B.card) (band_size hu hne i) (band_size hu hne j)
  have hA : A.card ≤ b := (Nat.cast_le (α := ℝ)).mp (ha.trans hb)
  have hAB : A.card * B.card ≤ b ^ 2 := by
    exact_mod_cast hsq.trans (pow_le_pow_left₀ (exp_pos _).le hb 2)
  have hc : 2 * A.card * B.card ≤ (6*b)^2 := by
    rw [mul_assoc, mul_pow]
    exact Nat.mul_le_mul (by decide) hAB
  let D := (Shapes.distances P).image (fun d => sqrt d.val)
  have hbound := cross (A.image embed) (B.image embed) D b (6*b)
    (band_circle two hu hne hi' hj')
    (by rw [card_image_of_injective _ embed_injective]; omega)
    (by rw [card_image_of_injective _ embed_injective, card_image_of_injective _ embed_injective]
        exact hc)
  rw [card_image_of_injective _ embed_injective, card_image_of_injective _ embed_injective] at hbound
  have hix : (i : ℝ) ≤ 2 * log P.card :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.floor_le (by linarith))
  have hlog := log_scale hi' hN hix (band_size hu hne i)
  refine (mixed_complex A B P).trans ((Nat.cast_le.mpr hbound).trans ?_)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_assoc 2 (A.card : ℝ)]
  refine le_trans ?_ (final_scale hN hl)
  gcongr

/-- The mixed estimate follows uniformly in the ground field, number of
distances, and collinearities, with exponent two on the logarithmic loss. -/
theorem mixed_of_crossed (two : TwoCircles) (cross : CrossedCount) : MixedInput := by
  intro C b
  have growth : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (growth.eventually_ge_atTop (max 1 threshold))
  refine ⟨2, by norm_num, n₀, ?_⟩
  intro K _ P hn _ _ U hu hne i hi j hj
  obtain ⟨hN,hl⟩ := max_le_iff.mp (h₀ P.card hn)
  rcases le_total i j with hij | hji
  · exact ordered_band_bound two cross hu hne hN hl hi hij
  · rw [mixed_comm, add_comm (i : ℝ) (j : ℝ)]
    exact ordered_band_bound two cross hu hne hN hl hj hji

end
end Erdos657.Lower
