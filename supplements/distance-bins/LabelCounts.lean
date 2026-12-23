import Erdos657.LocalComparison

/-!
# Sharp coefficients when distinct distance labels share a displayed value

The energy counts equal original labels. Only the label measure uses the
displayed values. No statement about an arbitrary realization of a
multiplicity vector by a planar point set is needed in this file.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace LabelCounts
open Erdos657.LocalComparison
variable {D Ω : Type*} [DecidableEq Ω]

/-- The optimal uniform coefficient is the ratio of the two counts.
The formulation without division also covers empty supports. -/
theorem coefficient_iff (s : Finset D) (f : D → Ω) (c : ℝ) :
    (∀ e : D → ℕ, (∑ d ∈ s, (e d : ℝ)) ^ 2 ≤
      c * (s.image f).card * (∑ d ∈ s, (e d : ℝ)^2)) ↔
    (s.card : ℝ) ≤ c * (s.image f).card := by
  constructor
  · intro h
    by_cases empty : s = ∅
    · simp [empty]
    have pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
    have one := h (fun _ => 1)
    simp only [Nat.cast_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at one
    rw [sq] at one
    exact le_of_mul_le_mul_right one pos
  · intro h e
    have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun d => (e d : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))

/-- A cap on the number of original labels per output is sufficient. -/
theorem bounded_fibers (s : Finset D) (f : D → Ω) (m : ℕ)
    (hm : ∀ z ∈ s.image f, (s.filter (fun d => f d = z)).card ≤ m)
    (e : D → ℕ) :
    (∑ d ∈ s, (e d : ℝ)) ^ 2 ≤ (m : ℝ) * (s.image f).card * (∑ d ∈ s, (e d : ℝ)^2) := by
  apply (coefficient_iff s f m).mpr _ e
  exact_mod_cast card_le_mul_card_image s m hm

/-- Exact slack, in a form that needs no division. -/
theorem dispersion (s : Finset D) (v : D → ℝ) :
    (∑ d ∈ s, ∑ b ∈ s, (v d - v b)^2) =
      2 * ((s.card : ℝ) * (∑ d ∈ s, (v d)^2) - (∑ d ∈ s, v d)^2) := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, nsmul_eq_mul]
  simp only [← mul_sum]
  ring

variable [MeasurableSpace Ω]

/-- Distinct output values counted with mass 1/n each. -/
def displayed (n : ℕ) (s : Finset D) (f : D → Ω) : FiniteMeasure Ω :=
  labelMeasure n (s.image f) id

/-- A local bound on the ratio of the label counts suffices. -/
theorem finite_display (n : ℕ) (s : Finset D) (f : D → Ω) (e : D → ℕ)
    {F : Set Ω} [DecidablePred (fun d => f d ∈ F)] [DecidablePred (fun z => id z ∈ F)]
    (hF : MeasurableSet F) (cover : ∀ d ∈ s, e d ≠ 0 → f d ∈ F)
    (c δ : ℝ)
    (count : ((s.filter fun d => f d ∈ F).card : ℝ) / n ≤
      c * (((s.image f).filter fun z => id z ∈ F).card / (n : ℝ)) + δ) :
    edgeMass n s e ^ 2 ≤ (c * (displayed n s f F : ℝ) + δ) * comparisonMass n s e := by
  refine (finite_comparison n s e f hF cover).trans ?_
  apply mul_le_mul_of_nonneg_right
  · rw [displayed, labelMeasure_apply _ _ _ hF, labelMeasure_apply _ _ _ hF]
    exact count
  · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)


variable [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]

/-- Coalescing at a controlled cost. Excess mass can tend to zero even if
some individual outputs have arbitrarily many preimages. -/
theorem limit_display {n : ℕ → ℕ} {s : ℕ → Finset D} {e : ℕ → D → ℕ}
    {f : ℕ → D → Ω} {p q c : ℝ} {δ : ℕ → ℝ} {ν : FiniteMeasure Ω} {F : Set Ω}
    (hc : 0 ≤ c) (hF : IsClosed F)
    (cover : ∀ᶠ j in atTop, ∀ d ∈ s j, e j d ≠ 0 → f j d ∈ F)
    (budget : ∀ᶠ j in atTop, (labelMeasure (n j) (s j) (f j) F : ℝ) ≤
      c * (displayed (n j) (s j) (f j) F : ℝ) + δ j)
    (hp : Tendsto (fun j => edgeMass (n j) (s j) (e j)) atTop (𝓝 p))
    (hq : Tendsto (fun j => comparisonMass (n j) (s j) (e j)) atTop (𝓝 q))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hν : Tendsto (fun j => displayed (n j) (s j) (f j)) atTop (𝓝 ν)) :
    p ^ 2 ≤ c * (ν F : ℝ) * q := by
  have hr : Tendsto (fun b : ℝ => c * b * q) (𝓝[>] (ν F : ℝ)) (𝓝 (c * (ν F : ℝ) * q)) :=
    ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : (ν F : ℝ) < b := hb
  have lim : Tendsto (fun j => c * b + δ j) atTop (𝓝 (c * b)) := by
    simpa using (tendsto_const_nhds (x := c * b)).add hδ
  apply le_of_tendsto_of_tendsto (hp.pow 2) (lim.mul hq)
  filter_upwards [cover, budget, eventually_label_lt hν hF hb'] with j cov cost low
  refine (finite_comparison (n j) (s j) (e j) (f j) hF.measurableSet cov).trans ?_
  refine mul_le_mul_of_nonneg_right (cost.trans ?_) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_left low.le hc) _
  · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

#print axioms limit_display

#print axioms coefficient_iff
#print axioms bounded_fibers
#print axioms dispersion
#print axioms finite_display
end LabelCounts
