import PinCount
import AxisCount

/-!
# Combining two large coordinate fibers

Their intersection may already give the desired joint fiber. Otherwise
both fibers remain large after deleting their intersection, so translation
takes them to the two axes away from the origin.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {g : Turn K} {x y z w u v : Plane K}


private theorem side_mass {W : Finset (Plane K)} {M : ℕ}
    (big : P.card ≤ M * U.card) (small : ¬ P.card ≤ 2*M*W.card)
    (sub : U ⊆ W ∪ V) : P.card ≤ 2*M*V.card := by
  have h := big.trans (Nat.mul_le_mul_left M
    ((card_le_card sub).trans (card_union_le _ _)))
  rw [mul_add] at h
  rw [mul_assoc] at small ⊢
  omega

theorem first_pin (ha : Axes) (C M : ℕ) :
    ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ (F : Type) [Field F] (X Y : Plane K → F), Rules P X Y →
      ∀ a b : F, P.card ≤ M * (P.filter fun y => X y = a).card →
        P.card ≤ M * (P.filter fun y => Y y = b).card → Heavy P X Y D := by
  obtain ⟨D,N,axes⟩ := ha C (2*M)
  refine ⟨2*M + 2*M*D,N+1,?_⟩
  intro K P hn hp hd F inst X Y rules a b hx hy
  let W := P.filter fun y => X y = a ∧ Y y = b
  by_cases big : P.card ≤ 2*M*W.card
  · have pos : 0 < W.card := Nat.pos_of_mul_pos_left
      ((show 0 < P.card by omega).trans_le big)
    obtain ⟨x,hx'⟩ := card_pos.mp pos
    obtain ⟨h,ex,ey⟩ := mem_filter.mp hx'
    refine ⟨x,h,?_⟩
    rw [ex,ey]
    exact big.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  let U := P.filter fun y => X y = a ∧ Y y ≠ b
  let V := P.filter fun y => X y ≠ a ∧ Y y = b
  have su : P.card ≤ 2*M*U.card := by
    apply side_mass hx big
    intro y hy'
    obtain ⟨h,ex⟩ := mem_filter.mp hy'
    by_cases e : Y y = b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,ex,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,ex,e⟩)
  have sv : P.card ≤ 2*M*V.card := by
    apply side_mass hy big
    intro y hy'
    obtain ⟨h,ey⟩ := mem_filter.mp hy'
    by_cases e : X y = a
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e,ey⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e,ey⟩)
  have u : U ⊆ P := filter_subset _ _
  have v : V ⊆ P := filter_subset _ _
  have atom : Heavy (U ∪ V) X Y D := by
    apply unshift_heavy (a := a) (b := b)
    apply axes K P (by omega) hp hd F _ _ (rules.shift a b) U u V v su sv
    · intro y h
      obtain ⟨_,ex,ey⟩ := mem_filter.mp h
      exact ⟨sub_eq_zero.mpr ex,sub_ne_zero.mpr ey⟩
    · intro y h
      obtain ⟨_,ex,ey⟩ := mem_filter.mp h
      exact ⟨sub_ne_zero.mpr ex,sub_eq_zero.mpr ey⟩
  obtain ⟨x,hx',size⟩ := atom
  have mass : P.card ≤ 2*M*(U ∪ V).card :=
    su.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
  have h := atom_of_subset (X := X) (Y := Y) (x := x) (D := D)
    (union_subset u v) mass ⟨hx',size⟩
  exact ⟨x,h.1,h.2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

#print axioms first_pin

end Erdos657.Geometry.Residues
