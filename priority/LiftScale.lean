import DigitChild
import LiftNormalize

/-!
# Scaling each local coordinate by an attained displacement

A leading radius is attained from any chosen center. Dividing by such
a displacement gives integral coordinates on the population, and the
open unit balls recover the original strict inequalities everywhere.
-/

namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Lower Erdos657.Lower.LocalSites
open scoped Classical WithZero

variable {K : Subfield ℝ} [NumberField (complexField K)] {p : Prime K}
  {U : Finset (Plane K)} {r s : ℤᵐ⁰} {C M : ℕ}

private theorem scaled_component (f : Plane K → complexField K)
    (sub : ∀ x y, f (x-y) = f x - f y)
    (h : SpreadAt U (fun v => p.valuation (complexField K) (f v)) r M)
    {o : Plane K} (ho : o ∈ U) :
    ∃ (Z : Plane K → complexField K) (c : complexField K),
      (∀ x ∈ U, p.valuation (complexField K) (Z x) ≤ 1) ∧
      (∀ x y, Z x - Z y = c * f (x-y)) ∧
      (∀ x y, p.valuation (complexField K) (Z x - Z y) < 1 ↔
        p.valuation (complexField K) (f (x-y)) < r) := by
  have n : 0 < U.card := card_pos.mpr ⟨o,ho⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (n.trans_le (h.2.2 o ho)))
  have level : p.valuation (complexField K) (f (w-o)) = r := (mem_filter.mp hw).2
  let Z := fun x => f (x-o) / f (w-o)
  have gap (x y : Plane K) : Z x - Z y = f (x-y) / f (w-o) := by
    unfold Z
    rw [← sub_div,← sub,sub_sub_sub_cancel_right]
  refine ⟨Z,(f (w-o))⁻¹,?_,?_,?_⟩
  · intro x hx
    unfold Z
    rw [Valuation.map_div,level,div_le_one₀ h.1]
    exact h.2.1 o ho x hx
  · intro x y
    rw [gap,div_eq_mul_inv,mul_comm]
  intro x y
  rw [gap,Valuation.map_div,level,div_lt_one₀ h.1]

theorem scaled_coordinates (a : Active U p r s C M) (hu : U.Nonempty) :
    ∃ (Z W : Plane K → complexField K) (c d : complexField K),
      (∀ x ∈ U, p.valuation (complexField K) (Z x) ≤ 1 ∧
        p.valuation (complexField K) (W x) ≤ 1) ∧
      (∀ x y, Z x - Z y = c * complexCode (x-y) ∧
        W x - W y = d * complexCode (mirror (x-y))) ∧
      (∀ x y, (p.valuation (complexField K) (Z x - Z y) < 1 ↔ radius p (x-y) < r) ∧
        (p.valuation (complexField K) (W x - W y) < 1 ↔ (radius p ∘ mirror) (x-y) < s)) := by
  obtain ⟨o,ho⟩ := hu
  obtain ⟨Z,c,hz,cz,rz⟩ := scaled_component (p := p) complexCode complexCode_sub a.1 ho
  have sub (x y : Plane K) : complexCode (mirror (x-y)) =
      complexCode (mirror x) - complexCode (mirror y) := by
    rw [mirror_sub,complexCode_sub]
  obtain ⟨W,d,hw,cw,rw⟩ := scaled_component (p := p) (complexCode ∘ mirror) sub a.2.1 ho
  exact ⟨Z,W,c,d,fun x hx => ⟨hz x hx,hw x hx⟩,fun x y => ⟨cz x y,cw x y⟩,
    fun x y => ⟨rz x y,rw x y⟩⟩

#print axioms scaled_coordinates

end Erdos657.Geometry.Arrays
