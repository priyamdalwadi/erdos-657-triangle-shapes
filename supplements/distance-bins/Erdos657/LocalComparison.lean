import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Ring

/-!
# A local lower bound for the comparison mass

For a fixed pair of cells, e d counts its ordered edges of original label d.
The square (e d)^2 counts ordered pairs of these edges, including repetitions.
The enlargement F contains the output of every label used by these cells.
Outputs can coincide, so the counting measure puts a separate atom at each
label's output even when several labels have the same output.

This is the counting and limit step of Chapter 19, §5 and its complex
counterpart. The cell masses and comparison masses are
assumed to converge, as on continuity sets. The label measures need only
converge weakly. No null-boundary hypothesis is required on the closed F.
-/

noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Erdos657.LocalComparison

variable {D Ω : Type*} [MeasurableSpace Ω]

/-- The fraction of ordered edges between the cells. -/
def edgeMass (n : ℕ) (s : Finset D) (e : D → ℕ) : ℝ :=
  (∑ d ∈ s, (e d : ℝ)) / (n : ℝ)^2

/-- The number of ordered comparisons within the cell pair divided by n³. -/
def comparisonMass (n : ℕ) (s : Finset D) (e : D → ℕ) : ℝ :=
  (∑ d ∈ s, (e d : ℝ)^2) / (n : ℝ)^3

private def labelAtom (x : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac x, inferInstance⟩

/-- The measure of all true labels with weight 1/n at their respective outputs. -/
def labelMeasure (n : ℕ) (s : Finset D) (out : D → Ω) : FiniteMeasure Ω :=
  (n : ℝ≥0)⁻¹ • ∑ d ∈ s, labelAtom (out d)

/-- Evaluation counts labels, even for a noninjective output map. -/
theorem labelMeasure_apply (n : ℕ) (s : Finset D) (out : D → Ω)
    {F : Set Ω} [DecidablePred (fun d => out d ∈ F)] (hF : MeasurableSet F) :
    (labelMeasure n s out F : ℝ) = ((s.filter (fun d => out d ∈ F)).card : ℝ) / n := by
  classical
  have h :
      (∑ d ∈ s, labelAtom (out d)) F =
        ((s.filter (fun d => out d ∈ F)).card : ℝ≥0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, FiniteMeasure.coeFn_add, Pi.add_apply, ih,
        labelAtom, FiniteMeasure.mk_apply, Measure.dirac_apply' _ hF]
      by_cases hmem : out d ∈ F
      · simp [Finset.filter_insert, hmem, hd, add_comm]
      · simp [Finset.filter_insert, hmem]
  rw [labelMeasure, FiniteMeasure.smul_apply, h, smul_eq_mul]
  simp [div_eq_mul_inv, mul_comm]

/-- The normalized finite Cauchy–Schwarz estimate with a local factor. -/
theorem finite_comparison (n : ℕ) (s : Finset D) (e : D → ℕ) (out : D → Ω)
    {F : Set Ω} (hF : MeasurableSet F) (hcover : ∀ d ∈ s, e d ≠ 0 → out d ∈ F) :
    edgeMass n s e ^ 2 ≤ (labelMeasure n s out F : ℝ) * comparisonMass n s e := by
  classical
  let t := s.filter (fun d => out d ∈ F)
  have hsum : (∑ d ∈ t, (e d : ℝ)) = ∑ d ∈ s, (e d : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hdt
    have he : e d = 0 := by
      by_contra hne
      exact hdt (Finset.mem_filter.mpr ⟨hd, hcover d hd hne⟩)
    simp [he]
  have hcs : (∑ d ∈ s, (e d : ℝ)) ^ 2 ≤ (t.card : ℝ) * ∑ d ∈ s, (e d : ℝ)^2 := by
    rw [← hsum]
    calc
      _ ≤ (t.card : ℝ) * ∑ d ∈ t, (e d : ℝ)^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun d => (e d : ℝ))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rw [labelMeasure_apply _ _ _ hF, edgeMass, comparisonMass, div_pow, div_mul_div_comm,
    show ((n : ℝ)^2)^2 = (n : ℝ) * n^3 by ring]
  exact div_le_div_of_nonneg_right hcs (by positivity)

variable [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]

/-- Weak convergence controls the mass of any fixed closed enlargement from above. -/
theorem eventually_label_lt {μ : FiniteMeasure Ω} {ν : ℕ → FiniteMeasure Ω}
    (hν : Tendsto ν atTop (𝓝 μ)) {F : Set Ω} (hF : IsClosed F)
    {b : ℝ} (hb : (μ F : ℝ) < b) :
    ∀ᶠ j in atTop, (ν j F : ℝ) < b := by
  have h := FiniteMeasure.limsup_measure_closed_le_of_tendsto hν hF
  have hlt : (μ : Measure Ω) F < ENNReal.ofReal b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hb
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hlt)] with j hj
  exact ENNReal.toReal_lt_of_lt_ofReal hj

/-- The local comparison inequality in the limit. The cells may be enlarged
into any fixed closed output set F that eventually covers their labels. -/
theorem local_comparison {n : ℕ → ℕ} {s : ℕ → Finset D}
    {e : ℕ → D → ℕ} {out : ℕ → D → Ω}
    {p q : ℝ} {μ : FiniteMeasure Ω} {F : Set Ω}
    (hF : IsClosed F)
    (hcover : ∀ᶠ j in atTop, ∀ d ∈ s j, e j d ≠ 0 → out j d ∈ F)
    (hp : Tendsto (fun j => edgeMass (n j) (s j) (e j)) atTop (𝓝 p))
    (hq : Tendsto (fun j => comparisonMass (n j) (s j) (e j)) atTop (𝓝 q))
    (hμ : Tendsto (fun j => labelMeasure (n j) (s j) (out j)) atTop (𝓝 μ)) :
    p ^ 2 ≤ (μ F : ℝ) * q := by
  have hright : Tendsto (fun b : ℝ => b * q) (𝓝[>] (μ F : ℝ)) (𝓝 ((μ F : ℝ) * q)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hright
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : (μ F : ℝ) < b := hb
  apply le_of_tendsto_of_tendsto (hp.pow 2) (tendsto_const_nhds.mul hq)
  filter_upwards [hcover, eventually_label_lt hμ hF hb'] with j hj hj'
  refine (finite_comparison (n j) (s j) (e j) (out j) hF.measurableSet hj).trans ?_
  refine mul_le_mul_of_nonneg_right hj'.le ?_
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

end Erdos657.LocalComparison
