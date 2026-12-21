import Erdos657.Shapes
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The exponent gap and the reduction, with outstanding assumptions explicit

This module does not import a proof of the conjecture. The three hypotheses
of the last theorem are mathematical tasks. In particular the bounded-degree
reduction and the lower shape estimate have not been formalized in full.
-/

namespace Erdos657.Reduction
open Erdos657.Shapes Erdos657.Heron

/-- Cubed shape count, with a deliberately loose coefficient. -/
theorem remove_excess {q t B : ℕ} (h : (t - 12*q^2)^3 ≤ 8*B*q^8) :
    t^3 ≤ (24^3 + 64*B)*q^8 := by
  rcases le_or_gt t (24*q^2) with ht | ht
  · have hq : q^6 ≤ q^8 := by
      by_cases h0 : q = 0
      · simp [h0]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ (24*q^2)^3 := Nat.pow_le_pow_left ht 3
      _ = 24^3*q^6 := by ring
      _ ≤ (24^3 + 64*B)*q^8 := Nat.mul_le_mul (Nat.le_add_right _ _) hq
  · calc
      _ ≤ (2*(t - 12*q^2))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(t - 12*q^2)^3 := by rw [mul_pow]; rfl
      _ ≤ 8*(8*B*q^8) := Nat.mul_le_mul_left _ h
      _ = (64*B)*q^8 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- 27/10 is strictly between the two asymptotic exponents. The integer
inequality avoids any use of floating point powers or asymptotic notation. -/
theorem size_cap {n t q C B : ℕ} (lower : n^27 ≤ t^10)
    (linear : q ≤ C*n) (upper : (t - 12*q^2)^3 ≤ 8*B*q^8) :
    n ≤ ((24^3 + 64*B)*C^8)^10 := by
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^80 from pow_pos (Nat.pos_of_ne_zero hn) _)
  calc
    n * n^80 = (n^27)^3 := by ring
    _ ≤ (t^10)^3 := Nat.pow_le_pow_left lower _
    _ = (t^3)^10 := by ring
    _ ≤ ((24^3 + 64*B)*q^8)^10 := Nat.pow_le_pow_left (remove_excess upper) _
    _ ≤ ((24^3 + 64*B)*(C*n)^8)^10 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left linear 8)) _
    _ = _ := by ring

theorem field_size_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C B : ℕ} (hU : UniformSquares K B) (P : Finset (K × K))
    (hD : (distances P).card ≤ C * P.card) (hT : P.card^27 ≤ (shapes P).card^10) :
    P.card ≤ ((24^3 + 64*B)*C^8)^10 :=
  size_cap hT hD (oriented_bound hU P)

/-- Distances seen from a pin are distinct. This forbids collinear
arithmetic progressions too. Squaring is injective on nonnegative reals. -/
def Proper {K : Type*} [Field K] (P : Finset (K × K)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z →
    Heron.sq (y - x) = Heron.sq (z - x) → y = z

def DegreeAtMost (K : Subfield ℝ) (b : ℕ) : Prop :=
  Module.Finite ℚ K ∧ Module.finrank ℚ K ≤ b

/-- The consequence of Chapter 33 needed here. It suffices to keep half
of the points, preserve properness, and not increase the number of distances. -/
def CoreReduction : Prop :=
  ∀ C : ℕ, ∃ b n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C*P.card →
    ∃ K : Subfield ℝ, DegreeAtMost K b ∧ ∃ R : Finset (K × K),
      Proper R ∧ P.card ≤ 2*R.card ∧ (distances R).card ≤ (distances P).card

/-- The precise uniform arithmetic input, including zeros of the sextic. -/
def SquareUniformity : Prop :=
  ∀ b : ℕ, ∃ B : ℕ, ∀ K : Subfield ℝ, DegreeAtMost K b → UniformSquares K B

/-- The required consequence of displacement entropy and direction recovery
in §§3–4. The exponent 27/10 leaves a margin of 1/20 below 11/4. -/
def ManyShapes : Prop :=
  ∀ C b : ℕ, ∃ n₀ : ℕ, ∀ K : Subfield ℝ, DegreeAtMost K b →
    ∀ R : Finset (K × K), n₀ ≤ R.card → Proper R →
    (distances R).card ≤ C * R.card → R.card^27 ≤ (shapes R).card^10

/-- Unbounded multiplier in the uniform, eventual sense. -/
def PlanarDivergence : Prop :=
  ∀ C : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card → Proper P →
    C*P.card < (distances P).card

/-- Conditional only. There is no claim here that the three inputs are proved. -/
theorem conditional_planar (core : CoreReduction) (arith : SquareUniformity)
    (many : ManyShapes) : PlanarDivergence := by
  intro C
  obtain ⟨b, n₁, hc⟩ := core C
  obtain ⟨B, hu⟩ := arith b
  obtain ⟨n₂, hm⟩ := many (2*C) b
  let cap := ((24^3 + 64*B)*(2*C)^8)^10
  refine ⟨n₁ + 2*n₂ + 2*cap + 1, ?_⟩
  intro P hn hp
  by_contra! hD
  obtain ⟨K, hK, R, hr, hsize, hq⟩ := hc P (by omega) hp hD
  have hq' : (distances R).card ≤ (2*C)*R.card :=
    calc
      _ ≤ C * P.card := hq.trans hD
      _ ≤ C * (2*R.card) := Nat.mul_le_mul_left C hsize
      _ = _ := by ring
  have hlow := hm K hK R (by omega) hr hq'
  have hmax : R.card ≤ cap := field_size_cap (hu K hK) R hq' hlow
  omega

end Erdos657.Reduction
