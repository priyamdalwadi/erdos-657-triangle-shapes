import AlphaTypes

/-!
# Marking comparisons between two coordinate axes

The vertical ordinate divided by the horizontal abscissa is symmetric
in a pair meeting both axes. It agrees for the two direct matches of
each comparison of edges in the product of the two axes.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {g : Turn K} {x y z w u v : Plane K}


def axisLinks (U V : Finset (Plane K)) := (U ×ˢ V) ∪ (V ×ˢ U)

def axisMark (X Y : Plane K → F) (p : Plane K × Plane K) :=
  (Y p.1 + Y p.2) / (X p.1 + X p.2)

theorem axisLinks_sub : axisLinks U V ⊆ (U ∪ V) ×ˢ (U ∪ V) :=
  union_subset (product_subset_product subset_union_left subset_union_right)
    (product_subset_product subset_union_right subset_union_left)

theorem axis_ne (vert : ∀ i ∈ U, X i = 0 ∧ Y i ≠ 0)
    (horiz : ∀ j ∈ V, X j ≠ 0 ∧ Y j = 0) :
    ∀ i ∈ U, ∀ j ∈ V, i ≠ j := by
  rintro i hi _ hj rfl
  exact (horiz i hj).1 (vert i hi).1

theorem axisMatches (vert : ∀ i ∈ U, X i = 0 ∧ Y i ≠ 0)
    (horiz : ∀ j ∈ V, X j ≠ 0 ∧ Y j = 0) :
    Matches (cycles U V) (axisLinks U V) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hw,hz⟩ := mem_product.mp h₂
  exact ⟨axis_ne vert horiz _ hx _ hy,mem_union_left _ (mem_product.mpr ⟨hx,hz⟩),
    mem_union_right _ (mem_product.mpr ⟨hy,hw⟩)⟩

theorem axisMark_inj (vert : ∀ i ∈ U, X i = 0 ∧ Y i ≠ 0)
    (horiz : ∀ j ∈ V, X j ≠ 0 ∧ Y j = 0)
    (hz : (x,z) ∈ axisLinks U V) (hw : (x,w) ∈ axisLinks U V)
    (e : axisMark X Y (x,z) = axisMark X Y (x,w)) : X z = X w ∧ Y z = Y w := by
  change (Y x + Y z) / (X x + X z) = (Y x + Y w) / (X x + X w) at e
  rcases mem_union.mp hz with h | h
  · obtain ⟨hx,hz⟩ := mem_product.mp h
    rcases mem_union.mp hw with j | j
    · obtain ⟨_,hw⟩ := mem_product.mp j
      obtain ⟨a,b⟩ := vert _ hx
      obtain ⟨c,d⟩ := horiz _ hz
      obtain ⟨f,g⟩ := horiz _ hw
      simp only [a,d,g,add_zero,zero_add] at e
      exact ⟨(mul_left_cancel₀ b ((div_eq_div_iff c f).mp e)).symm,d.trans g.symm⟩
    · exact (axis_ne vert horiz _ hx _ (mem_product.mp j).1 rfl).elim
  · obtain ⟨hx,hz⟩ := mem_product.mp h
    rcases mem_union.mp hw with j | j
    · exact (axis_ne vert horiz _ (mem_product.mp j).1 _ hx rfl).elim
    · obtain ⟨_,hw⟩ := mem_product.mp j
      obtain ⟨a,b⟩ := horiz _ hx
      have c := (vert _ hz).1
      have d := (vert _ hw).1
      simp only [b,c,d,zero_add,add_zero] at e
      exact ⟨c.trans d.symm,mul_right_cancel₀ a ((div_eq_div_iff a a).mp e)⟩

theorem axisMark_eq (hu : U ⊆ P) (hv : V ⊆ P) (rules : Rules P X Y)
    (vert : ∀ i ∈ U, X i = 0 ∧ Y i ≠ 0)
    (horiz : ∀ j ∈ V, X j ≠ 0 ∧ Y j = 0)
    (p : Quad K) (hp : p ∈ cycles U V) :
    axisMark X Y (p.1.1,p.2.2) = axisMark X Y (p.1.2,p.2.1) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hw,hz⟩ := mem_product.mp h₂
  have e := rules.prod _ (hu hx) _ (hv hy) _ (hu hw) _ (hv hz) (mem_filter.mp hp).2
  have a := (vert _ hx).1
  have b := (vert _ hw).1
  obtain ⟨c,d⟩ := horiz _ hy
  obtain ⟨f,g⟩ := horiz _ hz
  simp only [axisMark,a,b,d,g,zero_add,add_zero]
  apply (div_eq_div_iff f c).mpr
  rw [a,b,d,g] at e
  linear_combination -e

#print axioms axisMark_inj
#print axioms axisMark_eq

end Erdos657.Geometry.Residues
