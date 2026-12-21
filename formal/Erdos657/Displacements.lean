import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical estimates for the displacement argument

Section 3 of the main argument uses conditional entropy excesses `d j`.
Here `N` is log cardinality, `ε` bounds the error in a single contraction,
and `L` denotes the expected log count of feasible roots.

The inequalities from geometry and the entropy identities are hypotheses.
The estimates below are finite, with explicit error terms.
-/

namespace Erdos657.Displacements

open Finset

section Contraction

variable {d : ℕ → ℝ} {N ε L : ℝ} {k : ℕ}

/-- The averaged two-output estimate gives the one-step contraction. -/
theorem contraction
    (pair : ∀ j < k, 2 * N + d j + d (j + 1) ≤ 2 * N + 3 / 2 * d j + ε) :
    ∀ j < k, d (j + 1) ≤ d j / 2 + ε := by
  intro j hj
  linarith only [pair j hj]

/-- Iteration through a finite record. No recurrence beyond its last index is used. -/
theorem iterate_contraction (hε : 0 ≤ ε) (h₀ : d 0 ≤ N)
    (step : ∀ j < k, d (j + 1) ≤ d j / 2 + ε) :
    d k ≤ N / 2 ^ k + 2 * ε := by
  induction k with
  | zero =>
    rw [pow_zero, div_one]
    linarith
  | succ k ih =>
    have hk := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    rw [pow_succ, ← div_div]
    linarith only [step k (Nat.lt_succ_self k), hk]

/-- The depth used in the manuscript. -/
noncomputable def depth (N : ℝ) : ℕ := ⌈2 * Real.logb 2 N⌉₊

theorem depth_bounds (hN : 1 < N) :
    0 < depth N ∧ (depth N : ℝ) < 2 * Real.logb 2 N + 1 ∧ N ^ 2 ≤ 2 ^ depth N := by
  have hp : 0 < 2 * Real.logb 2 N :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) hN)
  refine ⟨Nat.ceil_pos.mpr hp, Nat.ceil_lt_add_one hp.le, ?_⟩
  have h : 0 < N := by linarith
  rw [← Real.rpow_natCast 2 (depth N),
    ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (pow_pos h 2), Real.logb_pow]
  simpa [depth] using Nat.le_ceil (2 * Real.logb 2 N)

theorem contraction_at_depth (hN : 1 < N) (hε : 0 ≤ ε) (h₀ : d 0 ≤ N)
    (step : ∀ j < depth N, d (j + 1) ≤ d j / 2 + ε) :
    d (depth N) ≤ 1 / N + 2 * ε := by
  apply (iterate_contraction hε h₀ step).trans
  apply add_le_add_left
  apply (div_le_div_iff₀ (by positivity) (by linarith : 0 < N)).mpr
  simpa [pow_two] using (depth_bounds hN).2.2

/-- Telescoping keeps the endpoint term. Only the last excess needs a lower bound. -/
theorem telescope (step : ∀ j < k, d (j + 1) ≤ d j / 2 + ε) :
    (∑ j ∈ range k, d j) + 2 * d k ≤ 2 * d 0 + 2 * k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [hk, step k (Nat.lt_succ_self k)]

/-- Sum once from index zero and once from index one. -/
theorem sum_bounds (hk : 0 < k) (hend : 0 ≤ d k)
    (step : ∀ j < k, d (j + 1) ≤ d j / 2 + ε) :
    (∑ j ∈ range k, d j) ≤ 2 * d 0 + 2 * k * ε ∧
    (∑ j ∈ range k, d j) ≤ d 0 + 2 * d 1 + 2 * ((k : ℝ) - 1) * ε := by
  constructor
  · linarith only [telescope step, hend]
  · cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ k =>
      have tail := telescope (d := fun i => d (i + 1)) (k := k) (ε := ε)
        (fun j hj => step (j + 1) (Nat.succ_lt_succ hj))
      rw [sum_range_succ', Nat.cast_succ]
      linarith only [tail, hend]

/-- The chain rule plus the two sums force the first two excesses to be large. -/
theorem two_excesses (hk : 0 < k) (hend : 0 ≤ d k) (hε : 0 ≤ ε)
    (step : ∀ j < k, d (j + 1) ≤ d j / 2 + ε)
    (chain : N - L = ∑ j ∈ range k, d j) :
    (N - L) / 2 - k * ε ≤ d 0 ∧
      3 / 4 * (N - L) - 3 / 2 * k * ε ≤ d 0 + d 1 := by
  obtain ⟨h₁, h₂⟩ := sum_bounds hk hend step
  constructor <;> linarith only [chain, h₁, h₂, hε]

/-- Joint entropy of the two displacements before removing repeated vertices. -/
theorem two_leaves (hk : 0 < k) (hend : 0 ≤ d k) (hε : 0 ≤ ε)
    (step : ∀ j < k, d (j + 1) ≤ d j / 2 + ε)
    (chain : N - L = ∑ j ∈ range k, d j) :
    11 / 4 * N - 3 / 4 * L - 3 / 2 * k * ε ≤ 2 * N + d 0 + d 1 := by
  linarith only [(two_excesses hk hend hε step chain).2]

end Contraction

section IndependentRecords

variable {α : Type*} {S : Finset α} {w : α → ℝ}

/-- Finite average with the specified masses. -/
noncomputable def avg (S : Finset α) (w f : α → ℝ) : ℝ := ∑ i ∈ S, w i * f i

private theorem avg_le (hw : ∀ i ∈ S, 0 ≤ w i) {f g : α → ℝ}
    (h : ∀ i ∈ S, f i ≤ g i) : avg S w f ≤ avg S w g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

private theorem avg_affine (mass : ∑ i ∈ S, w i = 1) (a b c : ℝ) (f g : α → ℝ) :
    avg S w (fun i => a + b * f i + c * g i) = a + b * avg S w f + c * avg S w g := by
  unfold avg
  calc
    _ = ∑ i ∈ S, (w i * a + b * (w i * f i) + c * (w i * g i)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← sum_mul, mass, one_mul,
      ← mul_sum, ← mul_sum]

/-- The indicator that a log root count exceeds the threshold. -/
noncomputable def large (t x : ℝ) : ℝ := if t < x then 1 else 0

/-- The probability of a large root set controls its expected log size. -/
theorem mean_le_of_tail {N t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ i ∈ S, 0 ≤ w i) (mass : ∑ i ∈ S, w i = 1)
    {r : α → ℝ} (hr : ∀ i ∈ S, r i ≤ N) :
    avg S w r ≤ t + N * avg S w (fun i => large t (r i)) := by
  have bound : avg S w r ≤ avg S w (fun i => t + 0 * r i + N * large t (r i)) := by
    apply avg_le hw
    intro i hi
    by_cases h : t < r i
    · simp [large, h]
      linarith only [hr i hi, ht]
    · simpa [large, h] using le_of_not_gt h
  rw [avg_affine mass] at bound
  simpa using bound

/-- Average the conditional difference estimate over two independent records.
The extra gain is multiplied by the square of the one-record probability. -/
theorem mean_gain {r : α → ℝ} {D : α → α → ℝ} {G t : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (mass : ∑ i ∈ S, w i = 1)
    (gain : ∀ i ∈ S, ∀ j ∈ S,
      (r i + r j) / 2 + G * large t (r i) * large t (r j) ≤ D i j) :
    avg S w r + (avg S w (fun i => large t (r i))) ^ 2 * G ≤
      avg S w (fun i => avg S w (D i)) := by
  let l := fun i => large t (r i)
  calc
    _ = avg S w (fun i => avg S w r / 2 + 1 / 2 * r i + (G * avg S w l) * l i) := by
      rw [avg_affine mass]
      dsimp [l]
      ring
    _ ≤ _ := by
      apply avg_le hw
      intro i hi
      calc
        _ = avg S w (fun j => r i / 2 + 1 / 2 * r j + (G * l i) * l j) := by
          rw [avg_affine mass]
          ring
        _ ≤ _ := by
          apply avg_le hw
          intro j hj
          dsimp [l]
          linarith only [gain i hi j hj]

/-- Finite quantitative form of the two-sample root estimate. The input `subadd`
is the upper entropy bound conditional on the second record. -/
theorem remaining_roots {r : α → ℝ} {D : α → α → ℝ} {G t N E δ : ℝ} {k : ℕ}
    (hN : 0 ≤ N) (ht : 0 ≤ t) (hG : 0 < G) (hδ : δ ≤ E)
    (hw : ∀ i ∈ S, 0 ≤ w i) (mass : ∑ i ∈ S, w i = 1)
    (hr : ∀ i ∈ S, r i ≤ N)
    (gain : ∀ i ∈ S, ∀ j ∈ S,
      (r i + r j) / 2 + G * large t (r i) * large t (r j) ≤ D i j)
    (subadd : ((k : ℝ) + 1) * N - avg S w r + avg S w (fun i => avg S w (D i)) ≤
      (k + 1 : ℝ) * (N + δ)) :
    avg S w r ≤ t + N * Real.sqrt (((k : ℝ) + 1) * E / G) := by
  have hE := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (k : ℝ) + 1)
  apply (mean_le_of_tail ht hw mass hr).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hN
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hG).mpr
  linarith only [mean_gain hw mass gain, subadd, hE]

end IndependentRecords

section Distinct

variable {n u N H Hbad Hall : ℝ}

/-- The fraction of ordered triples with a repeated vertex is at most `3 / n`. -/
theorem repeated_probability (hn : 1 ≤ n)
    (count : u * n ^ 3 = n ^ 3 - n * (n - 1) * (n - 2)) :
    0 ≤ u ∧ u ≤ 3 / n := by
  have hn' : 0 < n := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos hn' 3)
    linarith only [count, sq_nonneg (n - 1), hn]
  · apply (le_div_iff₀ hn').mpr
    apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
    linarith only [count, hn']

/-- Remove the bad event using the entropy of its binary flag and a support bound. -/
theorem discard_repetitions (hN : 0 ≤ N) (hn : 1 ≤ n)
    (count : u * n ^ 3 = n ^ 3 - n * (n - 1) * (n - 2))
    (hH : 0 ≤ H) (bad : Hbad ≤ 3 * N)
    (mix : Hall ≤ Real.log 2 + (1 - u) * H + u * Hbad) :
    Hall - Real.log 2 - 9 * N / n ≤ H := by
  obtain ⟨hu, hu'⟩ := repeated_probability hn count
  have loss : u * Hbad ≤ 9 * N / n := by
    calc
      _ ≤ u * (3 * N) := mul_le_mul_of_nonneg_left bad hu
      _ ≤ 3 / n * (3 * N) := mul_le_mul_of_nonneg_right hu' (by positivity)
      _ = _ := by ring
  linarith only [mix, loss, mul_nonneg hu hH]

/-- Combined finite estimate for the two-leaf entropy on distinct vertices.

In the intended application `N = log n`, `t = η * N`, `G` is the entropy gain
on two large feasible root sets, and `D i j` is the difference entropy at
records `i` and `j`. The error `ε` is per contraction. The numerical bound
applies to any parameters satisfying the displayed hypotheses.
-/
theorem distinct_two_leaves {α : Type*} {S : Finset α} {w r : α → ℝ}
    {D : α → α → ℝ} {d : ℕ → ℝ} {t G ε : ℝ}
    (hN : 1 < N) (hn : 1 ≤ n) (ht : 0 ≤ t) (hG : 0 < G) (hε : 0 ≤ ε)
    (h₀ : d 0 ≤ N) (hend : 0 ≤ d (depth N))
    (pair : ∀ j < depth N, 2 * N + d j + d (j + 1) ≤ 2 * N + 3 / 2 * d j + ε)
    (hw : ∀ i ∈ S, 0 ≤ w i) (mass : ∑ i ∈ S, w i = 1)
    (hr : ∀ i ∈ S, r i ≤ N)
    (gain : ∀ i ∈ S, ∀ j ∈ S,
      (r i + r j) / 2 + G * large t (r i) * large t (r j) ≤ D i j)
    (subadd : ((depth N : ℝ) + 1) * N - avg S w r + avg S w (fun i => avg S w (D i)) ≤
      ((depth N : ℝ) + 1) * (N + d (depth N)))
    (chain : N - avg S w r = ∑ j ∈ range (depth N), d j)
    (count : u * n ^ 3 = n ^ 3 - n * (n - 1) * (n - 2))
    (hH : 0 ≤ H) (bad : Hbad ≤ 3 * N)
    (mix : 2 * N + d 0 + d 1 ≤ Real.log 2 + (1 - u) * H + u * Hbad) :
    11 / 4 * N - 3 / 4 * (t + N * Real.sqrt (((depth N : ℝ) + 1) * (1 / N + 2 * ε) / G))
      - 3 / 2 * depth N * ε - Real.log 2 - 9 * N / n ≤ H := by
  have hN' : 0 ≤ N := by linarith
  have step := contraction pair
  have terminal := contraction_at_depth hN hε h₀ step
  have roots := remaining_roots (k := depth N) hN' ht hG terminal hw mass hr gain subadd
  have joint := two_leaves (depth_bounds hN).1 hend hε step chain
  have distinct := discard_repetitions hN' hn count hH bad mix
  linarith only [roots, joint, distinct]

end Distinct

end Erdos657.Displacements
