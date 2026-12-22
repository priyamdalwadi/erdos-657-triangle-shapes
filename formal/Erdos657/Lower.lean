import Erdos657.Reduction
import Erdos657.Displacements
import Erdos657.Erasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From finite displacement and recovery estimates to the lower shape count

The constants in the contraction and energy gain may depend on the distance
multiplier and degree bound. The cutoff obtained here is uniform in the field
and the point set. All logarithms are natural.
-/

namespace Erdos657.Lower

open Filter Finset Real
open Erdos657.Reduction Erdos657.Shapes Erdos657.Displacements Erdos657.Erasure

noncomputable section

/-- The gain used for two feasible root sets with log sizes above `N / 100`. -/
def gain (c N : ℝ) := c * N ^ (1 / 200 : ℝ) / log N

private theorem log_power (A : ℝ) (k : ℕ) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A * log x ^ k ≤ b * x ^ r := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).const_mul_left A).def hb
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx'
  rw [rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx' r)] at hx
  exact (le_abs_self _).trans hx

/-- Both losses are small for fixed contraction constant and fixed positive gain
constant. In particular the squared logarithm from the two-record estimate is
absorbed by the power of exponent 1/200, even after division by a logarithm. -/
theorem small_errors {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop,
      1 < N ∧ 0 ≤ A * log N ∧ 0 < gain c N ∧
      (depth N : ℝ) * (A * log N) ≤ N / 100 ∧
      Real.sqrt (((depth N : ℝ) + 1) * (1 / N + 2 * (A * log N)) / gain c N) ≤
        1 / 100 := by
  let a := 2 / log 2 + 2
  let b := a * (1 + 2 * A)
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
    log_power b 2 (r := 1) (b := 1 / 100) (by norm_num) (by norm_num),
    log_power b 3 (r := 1 / 200) (b := c / 10000) (by norm_num) (by positivity)]
    with N hN hL h₂ h₃
  have hN' : 0 < N := by linarith
  have hl : 0 < log N := log_pos hN
  have hg : 0 < gain c N := by unfold gain; positivity
  have hk : (depth N : ℝ) + 1 ≤ a * log N := by
    have ht := (depth_bounds hN).2.1
    unfold a
    rw [Real.logb] at ht
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hL, ht]
  have hfrac : 1 / N ≤ 1 := by rw [div_le_iff₀ hN']; linarith
  have hε : 0 ≤ A * log N := by positivity
  have bound : ((depth N : ℝ) + 1) * (1 / N + 2 * (A * log N)) ≤ b * log N ^ 2 := by
    calc
      _ ≤ (a * log N) * ((1 + 2 * A) * log N) := by
        apply mul_le_mul hk _ (by positivity) (le_trans (by positivity) hk)
        linarith only [hfrac, hL]
      _ = _ := by unfold b; ring
  refine ⟨hN, hε, hg, ?_, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
  · rw [rpow_one] at h₂
    have h := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (depth N) : (0 : ℝ) ≤ _)
    have h' : 0 ≤ ((depth N : ℝ) + 1) * (1 / N) := by positivity
    linarith only [h, h', h₂, bound, hε]
  · apply (div_le_iff₀ hg).mpr
    refine bound.trans ?_
    unfold gain
    rw [← mul_div_assoc, le_div_iff₀ hl]
    linarith only [h₃]

section Sampling

variable {K : Subfield ℝ}

abbrev Plane (K : Subfield ℝ) := K × K

def output (t : Plane K × Plane K × Plane K) : Plane K × Plane K :=
  (t.2.1 - t.1, t.2.2 - t.1)

def label (v : Plane K × Plane K) := Heron.shape v.1 v.2

def support (P : Finset (Plane K)) := (triples P).image output

/-- The distribution induced by the uniform law on ordered distinct triples. -/
def prob (P : Finset (Plane K)) (v : Plane K × Plane K) : ℝ :=
  ((triples P).filter fun t => output t = v).card / ((triples P).card : ℝ)

def pairEntropy (P : Finset (Plane K)) := entropy (support P) (prob P)

theorem triples_nonempty {P : Finset (Plane K)} (hP : 3 ≤ P.card) : (triples P).Nonempty := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (P.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((P.erase x).erase y).card by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]; omega)
  simp only [mem_erase] at hy hz
  refine ⟨(x, y, z), ?_⟩
  simp only [triples, mem_filter, mem_product]
  exact ⟨⟨hx, hy.2, hz.2.2⟩, hy.1.symm, hz.2.1.symm, hz.1.symm⟩

theorem sample_law {P : Finset (Plane K)} (hP : 3 ≤ P.card) :
    (∀ v ∈ support P, 0 < prob P v) ∧ ∑ v ∈ support P, prob P v = 1 := by
  have hp : (0 : ℝ) < (triples P).card := by exact_mod_cast card_pos.mpr (triples_nonempty hP)
  constructor
  · intro v hv
    obtain ⟨t, ht, he⟩ := mem_image.mp hv
    apply div_pos _ hp
    exact_mod_cast card_pos.mpr (show ((triples P).filter fun t => output t = v).Nonempty from
      ⟨t, mem_filter.mpr ⟨ht, he⟩⟩)
  · have h := sum_fiberwise_of_maps_to (s := triples P) (t := support P) (g := output)
      (fun i hi => mem_image_of_mem output hi) (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    unfold prob
    rw [← sum_div, h, div_self hp.ne']

/-- Conditional prediction of the ordered pair given the shape. Only probabilities
on the actual support are used. A predictor may waste mass on other outcomes. -/
def Recover (P : Finset (Plane K)) (loss : ℝ) : Prop :=
  ∃ q : Plane K × Plane K → ℝ,
    (∀ v ∈ support P, 0 < q v) ∧
    (∀ t ∈ shapes P, (∑ v ∈ support P with label v = t, q v) ≤ 1) ∧
    (∑ v ∈ support P, prob P v * (-log (q v))) ≤ loss

theorem entropy_of_recover {P : Finset (Plane K)} (hP : 3 ≤ P.card)
    {loss : ℝ} (recov : Recover P loss) :
    0 < (shapes P).card ∧ pairEntropy P ≤ log (shapes P).card + loss := by
  have hs := card_pos.mpr ((triples_nonempty hP).image
    (fun t => Heron.shape (t.2.1 - t.1) (t.2.2 - t.1)))
  refine ⟨hs, ?_⟩
  have ht : (0 : ℝ) < (shapes P).card := by exact_mod_cast hs
  obtain ⟨q, hq, hsum, hcost⟩ := recov
  obtain ⟨hp, hmass⟩ := sample_law hP
  have maps : ∀ v ∈ support P, label v ∈ shapes P := by
    intro v hv
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨t, ht', rfl⟩
  have budget : (∑ v ∈ support P, q v / (shapes P).card) ≤ 1 := by
    rw [← sum_div, div_le_iff₀ ht, one_mul, ← sum_fiberwise_of_maps_to maps]
    simpa using sum_le_sum hsum
  apply (prediction _ _ _ hp (fun i hi => div_pos (hq i hi) ht) hmass budget).trans
  calc
    _ = (∑ v ∈ support P, prob P v * log (shapes P).card) +
        ∑ v ∈ support P, prob P v * (-log (q v)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro v hv
      rw [log_div (hq v hv).ne' ht.ne']
      ring
    _ ≤ _ := by rw [← sum_mul, hmass, one_mul]; exact add_le_add_right hcost _

end Sampling

section Stars

variable {K : Subfield ℝ} (P : Finset (Plane K))

/-- A pin and `k` leaves, including repetitions. Summing over samples instead of
distinct records accounts automatically for the multiplicity of each record. -/
abbrev Sample (k : ℕ) := ↥P × (Fin k → ↥P)

def weight (k : ℕ) (_ : Sample P k) : ℝ := (Fintype.card (Sample P k) : ℝ)⁻¹

def roots {k : ℕ} (s : Sample P k) : Finset (Plane K) :=
  P.filter fun x => ∀ i, x + ((s.2 i).val - s.1.val) ∈ P

def rootLog (k : ℕ) (s : Sample P k) := log (roots P s).card

def meanLog (k : ℕ) := avg univ (weight P k) (rootLog P k)

def excess (j : ℕ) := meanLog P j - meanLog P (j + 1)

def differenceEntropy (U V : Finset (Plane K)) : ℝ :=
  let S := U ×ˢ V
  let f : Plane K × Plane K → Plane K := fun p => p.1 - p.2
  entropy (S.image f) (fun v => (S.filter fun p => f p = v).card / (S.card : ℝ))

def difference (k : ℕ) (i j : Sample P k) := differenceEntropy (roots P i) (roots P j)

theorem roots_nonempty {k : ℕ} (s : Sample P k) : (roots P s).Nonempty := by
  refine ⟨s.1.val, mem_filter.mpr ⟨s.1.property, ?_⟩⟩
  intro i
  simp

theorem weights_sum (k : ℕ) (hP : P.Nonempty) : ∑ s, weight P k s = 1 := by
  obtain ⟨x, hx⟩ := hP
  have hs : Nonempty (Sample P k) := ⟨⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
  have h : (0 : ℝ) < Fintype.card (Sample P k) := by exact_mod_cast Fintype.card_pos
  unfold weight
  rw [sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel₀ h.ne']

theorem rootLog_le (k : ℕ) (s : Sample P k) : rootLog P k s ≤ log P.card := by
  apply log_le_log
  · exact_mod_cast card_pos.mpr (roots_nonempty P s)
  · exact_mod_cast card_le_card (filter_subset _ P)

theorem meanLog_zero (hP : P.Nonempty) : meanLog P 0 = log P.card := by
  have h (s : Sample P 0) : roots P s = P := by simp [roots]
  unfold meanLog avg rootLog
  simp_rw [h]
  rw [← sum_mul, weights_sum P 0 hP, one_mul]

theorem excess_zero (hP : P.Nonempty) : excess P 0 ≤ log P.card := by
  have h : 0 ≤ meanLog P 1 := by
    apply sum_nonneg
    intro s _
    apply mul_nonneg (by unfold weight; positivity)
    apply log_nonneg
    exact_mod_cast card_pos.mpr (roots_nonempty P s)
  unfold excess
  rw [meanLog_zero P hP]
  exact sub_le_self _ h

theorem excess_sum (hP : P.Nonempty) (k : ℕ) :
    log P.card - meanLog P k = ∑ j ∈ range k, excess P j := by
  unfold excess
  rw [sum_range_sub', meanLog_zero P hP]

theorem entropy_nonneg (hP : 3 ≤ P.card) : 0 ≤ pairEntropy P := by
  obtain ⟨hp, hm⟩ := sample_law hP
  apply sum_nonneg
  intro v hv
  apply mul_nonneg (hp v hv).le
  apply neg_nonneg.mpr
  apply log_nonpos (hp v hv).le
  rw [← hm]
  exact single_le_sum (f := prob P) (fun x hx => (hp x hx).le) hv

/-- Remaining finite displacement estimates. The last line is the entropy
comparison from removing repeated vertices. The other lines concern the
two-output support estimate, additive energy and conditional subadditivity. -/
def StarEstimates (A c : ℝ) : Prop :=
  let n := (P.card : ℝ)
  let N := log n
  let k := depth N
  let d := excess P
  let r := rootLog P k
  let w := weight P k
  (∀ j < k, 2 * N + d j + d (j+1) ≤ 2 * N + 3 / 2 * d j + A * log N) ∧
  (∀ i j, (r i + r j) / 2 + gain c N * large (N / 100) (r i) * large (N / 100) (r j)
    ≤ difference P k i j) ∧
  ((k : ℝ) + 1) * N - meanLog P k + avg univ w (fun i => avg univ w (difference P k i))
    ≤ ((k : ℝ) + 1) * (N + d k) ∧
  (let u := (n ^ 3 - n * (n - 1) * (n - 2)) / n ^ 3
   2 * N + d 0 + d 1 ≤ log 2 + (1 - u) * pairEntropy P + u * (3 * N))

end Stars

theorem finite_lower {K : Subfield ℝ} {P : Finset (Plane K)} {A c : ℝ}
    (hP : 1800 ≤ P.card) (hflag : 200 * log 2 ≤ log P.card)
    (hstar : StarEstimates P A c) (hrec : Recover P (log P.card / 100))
    (small : let N := log P.card
      1 < N ∧ 0 ≤ A * log N ∧ 0 < gain c N ∧
      (depth N : ℝ) * (A * log N) ≤ N / 100 ∧
      Real.sqrt (((depth N : ℝ) + 1) * (1 / N + 2 * (A * log N)) / gain c N) ≤
        1 / 100) :
    P.card ^ 27 ≤ (shapes P).card ^ 10 := by
  let n := (P.card : ℝ)
  let N := log n
  let k := depth N
  let w := weight P k
  let r := rootLog P k
  let d := excess P
  let u := (n ^ 3 - n * (n - 1) * (n - 2)) / n ^ 3
  have hn : 1800 ≤ n := by unfold n; exact_mod_cast hP
  have hn' : 0 < n := by linarith
  have hne : P.Nonempty := card_pos.mp (by omega)
  have hp : 3 ≤ P.card := by omega
  obtain ⟨hN, he, hg, hrecur, hsqrt⟩ := small
  obtain ⟨pair, hgain, subadd, mix⟩ := hstar
  have hN' : 0 < N := by exact hN.trans' zero_lt_one
  have hmass := weights_sum P k hne
  have hw : ∀ i ∈ univ, 0 ≤ w i := fun i _ => by unfold w weight; positivity
  have hgain' : ∀ i ∈ univ, ∀ j ∈ univ, (r i + r j) / 2 +
      gain c N * large (N / 100) (r i) * large (N / 100) (r j) ≤ difference P k i j :=
    fun i _ j _ => hgain i j
  have hend : 0 ≤ d k := by
    have h := mean_gain hw hmass hgain'
    have hpos := mul_nonneg (sq_nonneg (avg univ w (fun i => large (N / 100) (r i)))) hg.le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) + 1)
    change ((k : ℝ) + 1) * N - avg univ w r + avg univ w (fun i => avg univ w (difference P k i))
      ≤ ((k : ℝ) + 1) * (N + d k) at subadd
    linarith only [subadd, hpos, h]
  have count : u * n ^ 3 = n ^ 3 - n * (n - 1) * (n - 2) :=
    div_mul_cancel₀ _ (pow_ne_zero _ hn'.ne')
  have H := distinct_two_leaves (d := d) (N := N) (n := n) hN (by linarith)
    (by positivity : 0 ≤ N / 100) hg he (excess_zero P hne) hend pair hw hmass
    (fun i _ => rootLog_le P k i) hgain' subadd (excess_sum P hne k)
    count (entropy_nonneg P hp) (le_refl (3 * N)) mix
  obtain ⟨ht, upper⟩ := entropy_of_recover hp hrec
  have hrep : 9 * N / n ≤ N / 200 := by
    apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_left hn hN'.le]
  refine shape_threshold (by omega : 0 < P.card) ht (H := pairEntropy P)
    (a := N / 25) ?_ upper ?_
  · dsimp [N, n] at H hrep hN' ⊢
    linarith only [H, hrecur, hrep, hflag, mul_le_mul_of_nonneg_left hsqrt hN'.le]
  · unfold N n
    linarith

/-- The uniform finite inputs from §3. -/
def StarInput : Prop :=
  ∀ C b : ℕ, ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card → StarEstimates P A c

/-- The prediction needed from §4, at one fixed accuracy. -/
def RecoveryInput : Prop :=
  ∀ C b : ℕ, ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card → Recover P (log P.card / 100)

theorem many_shapes (star : StarInput) (recovery : RecoveryInput) : ManyShapes := by
  intro C b
  obtain ⟨A, c, hA, hc, n₁, h₁⟩ := star C b
  obtain ⟨n₂, h₂⟩ := recovery C b
  have growth : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₃, h₃⟩ := eventually_atTop.1 (growth.eventually (small_errors hA hc))
  obtain ⟨n₄, h₄⟩ := eventually_atTop.1 (growth.eventually_ge_atTop (200 * log 2))
  refine ⟨1800 + n₁ + n₂ + n₃ + n₄, ?_⟩
  intro K hK P hn hp hd
  exact finite_lower (by omega) (h₄ P.card (by omega))
    (h₁ K hK P (by omega) hp hd) (h₂ K hK P (by omega) hp hd) (h₃ P.card (by omega))

end
end Erdos657.Lower
