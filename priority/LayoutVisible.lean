import LayoutVisibleCore

/-!
# Uniform projection bounds on the union of the two islands
-/
noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Geometry.Residues Erdos657.Geometry.Tube Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o e x y : Plane K}
  {I C n : ℕ} {r d B η M : ℝ} {u v : ℂ}

theorem span_union (sub : U ⊆ P) (sub' : V ⊆ P)
    (thin : Tube.Tube P X Y 1 0 r) (hm : 2 ≤ M) (large : 3*r ≤ d)
    (near : parallel U V X Y u v (24*r)) (far : d+24*r ≤ ‖u‖)
    (lu : ∀ x ∈ U, ∀ y ∈ U, span X Y x y ≤ M*‖X y+Y y-(X x+Y x)‖)
    (lv : ∀ x ∈ V, ∀ y ∈ V, span X Y x y ≤ M*‖X y+Y y-(X x+Y x)‖) :
    ∀ x ∈ U ∪ V, ∀ y ∈ U ∪ V, span X Y x y ≤ M*‖X y+Y y-(X x+Y x)‖ := by
  have cross (x) (hx : x ∈ U) (y) (hy : y ∈ V) : 3*r ≤ ‖X y-X x‖ := by
    have a := (near x hx y hy).1
    have b : ‖u‖ ≤ ‖X y-X x‖ + ‖X y-X x-u‖ := by
      simpa using norm_sub_le (X y-X x) (X y-X x-u)
    linarith
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact lu x hx y hy
  · exact span_across hm (chord_near thin (sub hx) (sub' hy)) (cross _ hx _ hy)
  · exact span_across hm (chord_near thin (sub' hx) (sub hy))
      (by rw [norm_sub_rev]; exact cross _ hy _ hx)
  · exact lv x hx y hy

theorem Window.visible_bounds (w : Window C I n η P U V σ s t o e (12*r) (12*r) d)
    (ho : o ∈ P) (he : e ∈ P) (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (thin : Tube.Tube P (horizontal σ s t) (vertical σ s t) 1 0 r)
    (hm : 2 ≤ M) (small : 4*M*r ≤ d)
    (lu : ∀ x ∈ U, ∀ y ∈ U, span (horizontal σ s t) (vertical σ s t) x y ≤
      M*‖horizontal σ s t y + vertical σ s t y - (horizontal σ s t x + vertical σ s t x)‖)
    (lv : ∀ x ∈ V, ∀ y ∈ V, span (horizontal σ s t) (vertical σ s t) x y ≤
      M*‖horizontal σ s t y + vertical σ s t y - (horizontal σ s t x + vertical σ s t x)‖) :
    let X := horizontal σ s t
    let Y := vertical σ s t
    let u := X e-X o
    let v := Y e-Y o
    parallel U V X Y u v (24*r) ∧
    ∀ x ∈ U ∪ V, ∀ y ∈ U ∪ V,
      span X Y x y ≤ (2*M/d)*‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖ ∧
      ‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖ ≤ 6*B*gap X Y x y := by
  intro X Y u v
  have hr : 0 < r := by linarith [w.rad]
  have hd : 8*r ≤ d := by nlinarith
  have far : d+24*r ≤ ‖u‖ := by
    change d+24*r ≤ ‖horizontal σ s t e-horizontal σ s t o‖
    linarith [w.dx]
  have large : d ≤ ‖u‖ := by linarith
  have near : ‖v-u‖ ≤ 2*r := chord_near thin ho he
  have b : ‖u‖ ≤ B+B := (norm_sub_le _ _).trans (add_le_add (box _ he) (box _ ho))
  have a : ‖v‖ ≤ 2*r + ‖u‖ := by
    rw [show v = v-u+u by ring]
    exact (norm_add_le _ _).trans (add_le_add near le_rfl)
  have par : parallel U V X Y u v (24*r) := parallel_disks w.box w.box'
  have all := span_union w.left w.right thin hm (by linarith : 3*r ≤ d) par far lu lv
  refine ⟨par,?_⟩
  intro x hx y hy
  exact ⟨projection_lower w.sep hm small large near (all _ hx _ hy),
    projection_upper (by linarith : ‖u‖ ≤ 3*B) (by linarith : ‖v‖ ≤ 3*B) X Y x y⟩

#print axioms Window.visible_bounds
end Erdos657.Geometry.Shells
