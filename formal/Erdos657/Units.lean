import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# A uniform finite list of ratios with identical logarithmic records

The number field may vary. The degree bound and the bound on every conjugate
give a single box for the integer coefficients of the minimal polynomial.
Only integrality of a ratio is needed, so the result applies in particular
to units.
-/

noncomputable section
namespace Erdos657.Lower

open Polynomial Module

/-- Unlike a finiteness statement in a fixed number field, this set contains
the images of all the relevant algebraic integers in ℂ at once. -/
theorem finite_integral_conjugates (b : ℕ) (B : ℝ) :
    Set.Finite {z : ℂ | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ b ∧
      ∀ w ∈ (minpoly ℚ z).rootSet ℂ, ‖w‖ ≤ B} := by
  classical
  let C : ℕ := ⌈max B 1 ^ b * b.choose (b / 2)⌉₊
  have finite := bUnion_roots_finite (algebraMap ℤ ℂ) b (Set.finite_Icc (-C : ℤ) C)
  refine finite.subset ?_
  rintro z ⟨hi, hd, hb⟩
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  have hdeg : (minpoly ℤ z).natDegree ≤ b := by
    rwa [← (minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ), ← hmap]
  have hcoeff (i : ℕ) :
      ‖(minpoly ℚ z).coeff i‖ ≤ max B 1 ^ b * b.choose (b / 2) := by
    rw [← norm_algebraMap' ℂ, ← coeff_map (algebraMap ℚ ℂ)]
    exact coeff_bdd_of_roots_le _ (minpoly.monic (hi.tower_top : IsIntegral ℚ z))
      (IsAlgClosed.splits _) hd (fun w hw => hb w (Multiset.mem_toFinset.mpr hw)) i
  have box (i : ℕ) : (minpoly ℤ z).coeff i ∈ Set.Icc (-C : ℤ) C := by
    rw [Set.mem_Icc, ← abs_le, ← @Int.cast_le ℝ]
    refine (Eq.trans_le ?_ (hcoeff i)).trans (Nat.le_ceil _)
    rw [hmap, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
  exact Set.mem_iUnion.mpr ⟨minpoly ℤ z, Set.mem_iUnion.mpr ⟨⟨hdeg, box⟩,
    mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval ℤ z⟩⟩⟩

/-- One list, independent of the field and the choice of embedding. -/
def integralCandidates (b : ℕ) (B : ℝ) : Finset ℂ :=
  (finite_integral_conjugates b B).toFinset

variable {K : Type*} [Field K] [NumberField K] {b : ℕ}

theorem mem_integralCandidates (hd : finrank ℚ K ≤ b) (τ : K →+* ℂ)
    {x : K} (hi : IsIntegral ℤ x) {B : ℝ} (hb : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    τ x ∈ integralCandidates b B := by
  rw [integralCandidates, Set.Finite.mem_toFinset]
  have he : minpoly ℚ (τ x) = minpoly ℚ x :=
    minpoly.algHom_eq τ.toRatAlgHom τ.injective x
  refine ⟨hi.map τ.toIntAlgHom, ?_, ?_⟩
  · rw [he]
    exact (minpoly.natDegree_le x).trans hd
  · rw [he, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x]
    rintro _ ⟨σ, rfl⟩
    exact hb σ

/-- Matching integer parts of all the logarithms bounds the modulus of each
conjugate of the ratio by exp(1), hence by 3. -/
theorem ratio_mem_integralCandidates (hd : finrank ℚ K ≤ b) (τ : K →+* ℂ)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hi : IsIntegral ℤ (x / y))
    (hbin : ∀ σ : K →+* ℂ, ⌊Real.log ‖σ x‖⌋ = ⌊Real.log ‖σ y‖⌋) :
    τ x / τ y ∈ integralCandidates b 3 := by
  rw [← map_div₀]
  apply mem_integralCandidates hd τ hi
  intro σ
  have h₁ : 0 < ‖σ x‖ := norm_pos_iff.mpr (by simpa using σ.injective.ne hx)
  have h₂ : 0 < ‖σ y‖ := norm_pos_iff.mpr (by simpa using σ.injective.ne hy)
  have h := Int.lt_floor_add_one (Real.log ‖σ x‖)
  rw [hbin σ] at h
  rw [map_div₀, norm_div]
  refine (le_of_lt ((Real.log_lt_iff_lt_exp (div_pos h₁ h₂)).mp ?_)).trans
    Real.exp_one_lt_three.le
  rw [Real.log_div h₁.ne' h₂.ne']
  linarith only [h, Int.floor_le (Real.log ‖σ y‖)]

/-- A nonzero record class is bounded in size by the same uniform list.
The anchor may be any nonzero reference with the given records. -/
theorem card_of_integral_ratios (hd : finrank ℚ K ≤ b) (S : Finset K)
    {y : K} (hy : y ≠ 0) (hx : ∀ x ∈ S, x ≠ 0)
    (hi : ∀ x ∈ S, IsIntegral ℤ (x / y))
    (hbin : ∀ x ∈ S, ∀ σ : K →+* ℂ, ⌊Real.log ‖σ x‖⌋ = ⌊Real.log ‖σ y‖⌋) :
    S.card ≤ (integralCandidates b 3).card := by
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  refine Finset.card_le_card_of_injOn (fun x => τ x / τ y)
    (fun x h => ratio_mem_integralCandidates hd τ (hx x h) hy (hi x h) (hbin x h)) ?_
  intro x _ z _ he
  have hτ : τ y ≠ 0 := by simpa using τ.injective.ne hy
  exact τ.injective ((div_left_inj' hτ).mp he)

end Erdos657.Lower
