import DigitStep

/-!
# Refinement into common leading-digit classes

Two sites within one class are strictly closer than both coordinate
radii. A site outside such a class differs on at least one coordinate,
which gives a cut for the pair. In the first coordinate the spread
hypothesis supplies a single exterior layer for the entire class.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} [NumberField (complexField K)]
  {P S T E : Finset (Plane K)} {I : Finset (Finset (Plane K))}
  {p : Prime K} {r s : ℤᵐ⁰} {M C : ℕ} {x z : Plane K}

theorem digit_cover (a : Active S p r s C M) :
    ∀ x ∈ S, ∃ T ∈ digits S p r s, x ∈ T := by
  intro x hx
  refine ⟨_,mem_image_of_mem (digitClass S p r s) hx,mem_filter.mpr ⟨hx,?_⟩⟩
  rw [sub_self,(ultra_radius p).zero,(ultra_mirror p).zero]
  exact ⟨a.1.1,a.2.1.1⟩

theorem digit_subset (ht : T ∈ digits S p r s) : T ⊆ S := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp ht
  exact filter_subset _ _

theorem digit_inside (ht : T ∈ digits S p r s) (hx : x ∈ T) (hz : z ∈ T) :
    radius p (x-z) < r ∧ (radius p ∘ mirror) (x-z) < s := by
  obtain ⟨o,_,rfl⟩ := mem_image.mp ht
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hz
  exact ⟨((ultra_radius p).tri x z o).trans_lt (max_lt h₁ h₃),
    ((ultra_mirror p).tri x z o).trans_lt (max_lt h₂ h₄)⟩

theorem digit_outside (ht : T ∈ digits S p r s) (hx : x ∈ T) (hz : z ∈ S) (hn : z ∉ T) :
    r ≤ radius p (z-x) ∨ s ≤ (radius p ∘ mirror) (z-x) := by
  obtain ⟨o,_,rfl⟩ := mem_image.mp ht
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  by_contra! h
  apply hn
  refine mem_filter.mpr ⟨hz,?_,?_⟩
  · exact ((ultra_radius p).tri z o x).trans_lt (max_lt h.1
      ((ultra_radius p).swap o x |>.trans_lt h₁))
  exact ((ultra_mirror p).tri z o x).trans_lt (max_lt h.2
    ((ultra_mirror p).swap o x |>.trans_lt h₂))

theorem digit_child (sub : S ⊆ P) (size : P.card ≤ 40000*S.card) (a : Active S p r s C M)
    (ht : T ∈ digits S p r s) :
    Child P S T p (40000*M) := by
  obtain ⟨o,ho,eq⟩ := mem_image.mp ht
  let A := S.filter fun y => radius p (y-o) = r
  have many : S.card ≤ A.card*M := a.1.2.2 o ho
  have hA : 0 < A.card := Nat.pos_of_mul_pos_right
    ((card_pos.mpr (show S.Nonempty from ⟨o,ho⟩)).trans_le many)
  obtain ⟨w,hw⟩ := card_pos.mp hA
  obtain ⟨hw,level⟩ := mem_filter.mp hw
  refine ⟨w,hw,o,ho,?_⟩
  rw [level]
  refine ⟨a.1.1,fun _ hx _ hy => (digit_inside ht hx hy).1,?_⟩
  have reach : A ⊆ P.filter fun x => ∀ y ∈ T, radius p (x-y) = r := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨sub hx,fun y hy => ?_⟩
    rw [← eq] at hy
    exact ((ultra_radius p).long_side ((mem_filter.mp hy).2.1.trans_eq e.symm)).trans e
  refine (size.trans (Nat.mul_le_mul_left _ many)).trans ?_
  rw [show 40000*(A.card*M) = A.card*(40000*M) by ring]
  exact Nat.mul_le_mul_right _ (card_le_card reach)

theorem digit_step (sub : S ⊆ P) (size : P.card ≤ 40000*S.card) (a : Active S p r s C M)
    (covered : ∀ x ∈ S, x ∉ E → ∃ T ∈ digits S p r s, T ∈ I ∧ x ∈ T) :
    Step P S E I p C (40000*M) := by
  intro x hx he
  obtain ⟨T,ht,hI,hx'⟩ := covered x hx he
  refine ⟨T,hI,digit_subset ht,hx',Or.inr (Or.inr (digit_child sub size a ht)),?_⟩
  intro z hz he' hn
  obtain ⟨U,hu,hJ,hz'⟩ := covered z hz he'
  rcases digit_outside ht hx' hz hn with h|h
  · exact Or.inl ⟨⟨T,hI,hx',fun _ hy => (digit_inside ht hx' hy).1.trans_le h⟩,
      ⟨U,hJ,hz',fun _ hy => (digit_inside hu hz' hy).1.trans_le h⟩⟩
  exact Or.inr ⟨⟨T,hI,hx',fun _ hy => (digit_inside ht hx' hy).2.trans_le h⟩,
    ⟨U,hJ,hz',fun _ hy => (digit_inside hu hz' hy).2.trans_le h⟩⟩

#print axioms digit_cover
#print axioms digit_child
#print axioms digit_step

end Erdos657.Lower.LocalSites
