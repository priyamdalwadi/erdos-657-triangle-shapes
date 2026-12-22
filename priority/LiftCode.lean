import LiftRatio
import LiftResidue
import LiftScale

/-!
# A finite set of scalar residues for the two coordinates
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

variable [NumberField (complexField K)] {p : Prime K} {r s : ℤᵐ⁰}
  {M B : ℕ} {F : Type} [Field F] {π : complexField K → F}

structure ReductionMap (p : Prime K) (π : complexField K → F) : Prop where
  zero : ∀ x, p.valuation _ x ≤ 1 → (π x = 0 ↔ p.valuation _ x < 1)
  ops : ∀ x y, p.valuation _ x ≤ 1 → p.valuation _ y ≤ 1 →
    π (x-y) = π x - π y ∧ π (x*y) = π x * π y

theorem ReductionMap.eq (h : ReductionMap p π) {x y : complexField K}
    (hx : p.valuation _ x ≤ 1) (hy : p.valuation _ y ≤ 1) :
    π x = π y ↔ p.valuation _ (x-y) < 1 := by
  rw [← h.zero _ ((p.valuation _).map_sub_le hx hy),(h.ops _ _ hx hy).1,sub_eq_zero]

theorem digit_values (a : Active U p r s C M)
    (hc : (digits U p r s).card ≤ B)
    (f : Plane K → F)
    (h : ∀ x ∈ U, ∀ y ∈ U, radius p (x-y) < r →
      (radius p ∘ mirror) (x-y) < s → f x = f y) :
    (U.image f).card ≤ B := by
  let b (T : Finset (Plane K)) : F := if h : T.Nonempty then f h.choose else 0
  refine (card_le_card ?_).trans (card_image_le.trans hc : ((digits U p r s).image b).card ≤ B)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨A,ha,ax⟩ := digit_cover a x hx
  have he : A.Nonempty := ⟨x,ax⟩
  obtain ⟨h₁,h₂⟩ := digit_inside ha he.choose_spec ax
  refine mem_image.mpr ⟨A,ha,?_⟩
  unfold b
  rw [dite_eq_left he]
  exact h _ (digit_subset ha he.choose_spec) _ hx h₁ h₂

theorem ReductionMap.composed {D : F → Prop} {φ : F → ℂ} (h : ReductionMap p π)
    (good : Products D φ) :
    Products (fun x => p.valuation _ x ≤ 1 ∧ D (π x)) (φ ∘ π) := by
  intro a ha b hb c hc d hd e he f hf g hg j hj eq
  refine good _ ha.2 _ hb.2 _ hc.2 _ hd.2 _ he.2 _ hf.2 _ hg.2 _ hj.2 ?_
  have left := (h.ops (a-b) (c-d) ((p.valuation _).map_sub_le ha.1 hb.1)
    ((p.valuation _).map_sub_le hc.1 hd.1)).2
  have right := (h.ops (e-f) (g-j) ((p.valuation _).map_sub_le he.1 hf.1)
    ((p.valuation _).map_sub_le hg.1 hj.1)).2
  rw [(h.ops a b ha.1 hb.1).1,(h.ops c d hc.1 hd.1).1] at left
  rw [(h.ops e f he.1 hf.1).1,(h.ops g j hg.1 hj.1).1] at right
  exact left.symm.trans ((congrArg π eq).trans right)

theorem digit_scalar_count (a : Active U p r s C M)
    (hc : (digits U p r s).card ≤ B) (Z W : Plane K → F)
    (h : ∀ x ∈ U, ∀ y ∈ U, (Z x = Z y ↔ radius p (x-y) < r) ∧
      (W x = W y ↔ (radius p ∘ mirror) (x-y) < s)) :
    (U.image Z ∪ U.image W).card ≤ 2*B := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (digit_values a hc _ fun x hx y hy e _ => (h x hx y hy).1.mpr e)
    (digit_values a hc _ fun x hx y hy _ e => (h x hx y hy).2.mpr e))

#print axioms ReductionMap.composed
#print axioms digit_scalar_count

end Erdos657.Geometry.Arrays
