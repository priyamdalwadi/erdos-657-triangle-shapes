import RichJoined

/-!
# Two nested exterior levels having the same truncated product
Their second levels are in reverse order. Fixing a point of the later
level gives one product against the entire earlier class.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

theorem Ultra.exchange {f : Plane K → ℤᵐ⁰} (h : Ultra f) (x y : Plane K) :
    f (x-y) = f (y-x) := by
  have a (u v : Plane K) : f (u-v) ≤ f (v-u) := by
    simpa using h.sub 0 (v-u) (f (v-u)) (by rw [h.zero]; exact zero_le) le_rfl
  exact le_antisymm (a x y) (a y x)

theorem Ultra.exterior {f : Plane K → ℤᵐ⁰} (h : Ultra f) {x y o : Plane K}
    (hlt : f (y-o) < f (x-o)) : f (x-y) = f (x-o) := by
  apply le_antisymm
  · simpa only [sub_sub_sub_cancel_right] using h.sub (x-o) (y-o) _ le_rfl hlt.le
  by_contra! hsmall
  have he := h.sub (x-y) (o-y) (max (f (x-y)) (f (y-o)))
    (le_max_left _ _) (by rw [h.exchange o y]; exact le_max_right _ _)
  rw [sub_sub_sub_cancel_right] at he
  exact (max_lt hsmall hlt).not_ge he

variable [NumberField (complexField K)]

def capped (p : Prime K) (o : Plane K) (b : ℤᵐ⁰) (x : Plane K) :=
  max b (radius p (mirror (x-o)))

def productLevel (p : Prime K) (d : K) := radius p (d,0)

theorem product_eq (p : Prime K) (x y : Plane K) :
    productLevel p (lengthLabel x y) =
      radius p (x-y) * (radius p ∘ mirror) (x-y) := by
  rw [productLevel,lengthLabel,radius_product, (ultra_radius p).exchange y x]
  exact congrArg (radius p (x-y) * ·) ((ultra_mirror p).exchange y x)

theorem reverse_levels {r s a c : ℤᵐ⁰} (hs : s < r) (ha : 0 < a)
    (he : r*a = s*c) : a < c := by
  by_contra! h
  have h' := (mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ s)).trans_lt
    (mul_lt_mul_of_pos_right hs ha)
  exact h'.ne he.symm

theorem cross_product {p : Prime K} {x y o : Plane K} {b : ℤᵐ⁰} (hb : 0 < b)
    (h : radius p (y-o) < radius p (x-o))
    (eq : radius p (x-o) * capped p o b x = radius p (y-o) * capped p o b y) :
    productLevel p (lengthLabel y x) = radius p (x-o) * capped p o b y := by
  have he := reverse_levels h (hb.trans_le (le_max_left _ _)) eq
  let g := radius p ∘ mirror
  have h₁ : max b (g (x-o)) < max b (g (y-o)) := he
  have h₂ : max b (g (x-o)) < g (y-o) :=
    (lt_max_iff.mp h₁).resolve_left (not_lt.mpr (le_max_left _ _))
  rw [product_eq, (ultra_radius p).exchange y x, (ultra_radius p).exterior h,
    (ultra_mirror p).exterior ((le_max_right _ _).trans_lt h₂)]
  exact congrArg (radius p (x-o) * ·) (max_eq_right (le_max_left _ _ |>.trans h₂.le)).symm

#print axioms cross_product

end Erdos657.Lower.LocalSites
