import DigitChild

/-!
# Separating a digit class from a site outside it

Three partner classes suffice. When just one coordinate differs at its
leading radius, an equality of squared lengths would give an equality
between products of radii with strictly different sizes. We use the
split-coordinate product in the number field before taking valuations.
-/

namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} [NumberField (complexField K)]
  {S A B D : Finset (Plane K)} {p : Prime K}
  {r s : ℤᵐ⁰} {C M : ℕ} {x y z w : Plane K}

theorem split_gap_product (p : Prime K) {u v : Plane K} (e : Heron.sq u = Heron.sq v) :
    radius p (u-v) * (radius p ∘ mirror) u =
      radius p v * (radius p ∘ mirror) (v-u) := by
  have he : complexCode u * complexCode (mirror u) =
      complexCode v * complexCode (mirror v) := by
    rw [← complexCode_cmul,← complexCode_cmul,norm_product,norm_product,e]
  have h : complexCode (u-v) * complexCode (mirror u) =
      complexCode v * complexCode (mirror (v-u)) := by
    rw [complexCode_sub,mirror_sub,complexCode_sub,sub_mul,mul_sub,he]
  simp only [Function.comp_apply,radius,← map_mul,h]

omit [NumberField (complexField K)] in
private theorem gap_large {f : Plane K → ℤᵐ⁰} (h : Ultra f)
    (h₁ : r ≤ f (y-x)) (h₂ : f (w-z) < r) :
    r ≤ f ((z-x)-(w-y)) := by
  have big := h.long_side (x := y-x) (y := w-z) (z := 0) (by
    simpa only [sub_zero] using h₂.trans_le h₁)
  rw [sub_zero] at big
  rw [show (z-x)-(w-y) = (y-x)-(w-z) by abel,big]
  exact h₁

omit [NumberField (complexField K)] in
private theorem gap_small {f : Plane K → ℤᵐ⁰} (h : Ultra f)
    (h₁ : f (y-x) < r) (h₂ : f (w-z) < r) :
    f ((w-y)-(z-x)) < r := by
  rw [show (w-y)-(z-x) = (w-z)-(y-x) by abel]
  exact (h.sub (w-z) (y-x) _ (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h₂ h₁)

private theorem axis_both (ha : A ∈ digits S p r s) (hx : x ∈ A)
    (f : r ≤ radius p (y-x)) (g : s ≤ (radius p ∘ mirror) (y-x))
    (hz : z ∈ A) (hw : w ∈ A) : lengthLabel x z ≠ lengthLabel y w := by
  intro e
  have he := same_product p (x := z-x) (y := w-y) e
  obtain ⟨f₁,g₁⟩ := digit_inside ha hz hx
  obtain ⟨f₂,g₂⟩ := digit_inside ha hw hx
  have hf := ((ultra_radius p).swap w y).trans ((ultra_radius p).long_side (f₂.trans_le f))
  have hg := ((ultra_mirror p).swap w y).trans ((ultra_mirror p).long_side (g₂.trans_le g))
  change radius p (z-x) * (radius p ∘ mirror) (z-x) =
    radius p (w-y) * (radius p ∘ mirror) (w-y) at he
  rw [hf,hg] at he
  have pos : 0 < radius p (y-x) := zero_le.trans_lt (f₁.trans_le f)
  exact ((mul_le_mul_of_nonneg_right (f₁.le.trans f) zero_le).trans_lt
    (mul_lt_mul_of_pos_left (g₁.trans_le g) pos)).ne he

theorem class_separate (a : Active S p r s C M)
    (ha : A ∈ digits S p r s) (hb : B ∈ digits S p r s) (hc : D ∈ digits S p r s)
    (b : ∀ x ∈ A, ∀ z ∈ B, radius p (z-x) = r)
    (d : ∀ x ∈ A, ∀ z ∈ D, (radius p ∘ mirror) (z-x) = s)
    (hx : x ∈ A) (hy : y ∈ S) (no : y ∉ A) :
    ∃ T ∈ [A,B,D].toFinset, ∀ z ∈ T, ∀ w ∈ T, lengthLabel x z ≠ lengthLabel y w := by
  by_cases f : r ≤ radius p (y-x)
  · by_cases g : s ≤ (radius p ∘ mirror) (y-x)
    · exact ⟨A,by simp,fun _ hz _ hw => axis_both ha hx f g hz hw⟩
    refine ⟨D,by simp,?_⟩
    intro z hz w hw e
    have he := split_gap_product p (u := z-x) (v := w-y) e
    rw [d x hx z hz] at he
    obtain ⟨fz,gz⟩ := digit_inside hc hw hz
    have h₁ := gap_large (ultra_radius p) f fz
    have h₂ := gap_small (ultra_mirror p) (lt_of_not_ge g) gz
    have h₃ := a.1.2.1 y hy w (digit_subset hc hw)
    have lt := (mul_le_mul_of_nonneg_right h₃ zero_le).trans_lt
      (mul_lt_mul_of_pos_left h₂ a.1.1)
    exact (lt.trans_le (mul_le_mul_of_nonneg_right h₁ zero_le)).ne he.symm
  have g := (digit_outside ha hx hy no).resolve_left f
  refine ⟨B,by simp,?_⟩
  intro z hz w hw e
  have he := split_gap_product p (u := w-y) (v := z-x) (Eq.symm e)
  rw [b x hx z hz] at he
  obtain ⟨fz,gz⟩ := digit_inside hb hw hz
  have h₁ := gap_small (ultra_radius p) (lt_of_not_ge f) fz
  have h₂ := gap_large (ultra_mirror p) g gz
  have h₃ := a.2.1.2.1 y hy w (digit_subset hb hw)
  have lt := (mul_le_mul_of_nonneg_left h₃ zero_le).trans_lt
    (mul_lt_mul_of_pos_right h₁ a.2.1.1)
  exact (lt.trans_le (mul_le_mul_of_nonneg_left h₂ zero_le)).ne he

#print axioms split_gap_product
#print axioms class_separate

end Erdos657.Lower.LocalSites
