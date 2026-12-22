import RichJoined
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Reduction at a prime of the coefficient field

Each element in the valuation unit ball can be approximated by an
algebraic integer with error strictly less than one. Taking the class of
that integer modulo the prime is independent of the approximation.
The resulting map is used only on the unit ball.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays
open IsDedekindDomain NumberField Erdos657.Lower Erdos657.Lower.LocalSites
open scoped Classical WithZero

theorem residue_map {E : Type} [Field E] [NumberField E] (p : HeightOneSpectrum (𝓞 E)) :
    ∃ φ : E → (𝓞 E ⧸ p.asIdeal),
      (∀ x, p.valuation E x ≤ 1 → (φ x = 0 ↔ p.valuation E x < 1)) ∧
      (∀ x y, p.valuation E x ≤ 1 → p.valuation E y ≤ 1 →
        φ (x-y) = φ x - φ y ∧ φ (x*y) = φ x * φ y) := by
  let v := p.valuation E
  let j := algebraMap (𝓞 E) E
  let q := Ideal.Quotient.mk p.asIdeal
  have approx : ∀ x : E, v x ≤ 1 → ∃ a : 𝓞 E, v (j a - x) < 1 :=
    fun _ hx => p.exists_valuation_sub_lt_of_integer hx 1
  choose! z hz using approx
  let φ := fun x => q (z x)
  have agree {x : E} (hx : v x ≤ 1) (a : 𝓞 E) (ha : v (j a - x) < 1) :
      φ x = q a := by
    refine Ideal.Quotient.eq.mpr ((p.valuation_lt_one_iff_mem (K := E) _).mp ?_)
    change v (j (z x - a)) < 1
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_right] using v.map_sub_lt (hz x hx) ha
  refine ⟨φ,?_,?_⟩
  · intro x hx
    change q (z x) = 0 ↔ v x < 1
    rw [show q (z x) = 0 ↔ v (j (z x)) < 1 from
      Ideal.Quotient.eq_zero_iff_mem.trans (p.valuation_lt_one_iff_mem (K := E) _).symm]
    constructor
    · intro h
      simpa only [sub_sub_cancel] using v.map_sub_lt h (hz x hx)
    · intro h
      simpa only [sub_add_cancel] using v.map_add_lt (hz x hx) h
  intro x y hx hy
  constructor
  · change φ (x-y) = q (z x) - q (z y)
    rw [← map_sub]
    apply agree (v.map_sub_le hx hy)
    rw [map_sub j,sub_sub_sub_comm]
    exact v.map_sub_lt (hz x hx) (hz y hy)
  · change φ (x*y) = q (z x) * q (z y)
    rw [← map_mul]
    have hxy : v (x*y) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hy).trans hx
    apply agree hxy
    rw [map_mul,show j (z x)*j (z y) - x*y =
      (j (z x)-x)*j (z y) + x*(j (z y)-y) by ring]
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (p.valuation_le_one (K := E) (z y))).trans_lt
        (hz x hx)
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hx).trans_lt (hz y hy)

theorem lift_residue {K : Subfield ℝ} [NumberField (complexField K)] (p : Prime K) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), characteristic (complexField K) p ≤ ringChar F ∧
      ∃ φ : complexField K → F,
        (∀ x, p.valuation _ x ≤ 1 → (φ x = 0 ↔ p.valuation _ x < 1)) ∧
        (∀ x y, p.valuation _ x ≤ 1 → p.valuation _ y ≤ 1 →
          φ (x-y) = φ x - φ y ∧ φ (x*y) = φ x * φ y) := by
  let _ := Ideal.Quotient.field p.asIdeal
  exact ⟨𝓞 (complexField K) ⧸ p.asIdeal,inferInstance,inferInstance,le_rfl,residue_map p⟩

#print axioms residue_map
#print axioms lift_residue

end Erdos657.Geometry.Arrays
