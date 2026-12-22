import AdaptiveLine
import GridTube

/-!
# Affine height formulas in the two orientations
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

open Erdos657.Derivative

variable {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K}

private theorem affine_of_differences {X Z : Plane K → ℂ} {a : Plane K → Plane K}
    {b c : ℂ} (h : ∀ x ∈ D, ∀ y ∈ D, Z (a y)-Z (a x) =
      b*(X y-X x) + c*(Z y-Z x)) : ∃ d, HeightLaw D X Z a b c d := by
  rcases D.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨0,by simp [e,HeightLaw]⟩
  refine ⟨Z (a x)-b*X x-c*Z x,?_⟩
  intro y hy
  linear_combination h x hx y hy

def transverse (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) :=
  vertical σ s t x - horizontal σ s t x

theorem direct_height (σ : complexField K →+* ℂ) (s t : Vec) (A : Finset (Plane K))
    (unit : ‖(g.1 : ℂ)‖ = 1) :
    ∃ d, HeightLaw (sites A id g) (horizontal σ s t) (transverse σ s t)
      (target A id g) ((σ g.1)⁻¹-σ g.1) ((σ g.1)⁻¹) d := by
  apply affine_of_differences
  intro x hx y hy
  have hn : σ g.1 ≠ 0 := (map_ne_zero σ).mpr (by intro e; simp [e] at unit)
  have ax : Hit g x (target A id g x) := (target_spec hx).2
  have ay : Hit g y (target A id g y) := (target_spec hy).2
  have a := direct_horizontal σ s t ax ay
  have b : σ g.1 * (vertical σ s t (target A id g y)-vertical σ s t (target A id g x)) =
      vertical σ s t y-vertical σ s t x := by
    have e := congrArg σ (turn_mirror unit ay ax)
    simp only [mirror_sub,complexCode_sub,map_mul,map_sub] at e
    simp only [vertical,add_sub_add_right_eq_sub,← mul_sub]
    rw [← e]
    ring
  have e := congrArg (fun z => (σ g.1)⁻¹ * z) b
  rw [inv_mul_cancel_left₀ hn] at e
  unfold transverse
  linear_combination e - a

theorem reverse_height (σ : complexField K →+* ℂ) (s t : Vec) (A : Finset (Plane K))
    (unit : ‖(g.1 : ℂ)‖ = 1) (nz : s.1*s.2 ≠ 0) :
    let u := reverse_coef σ s g
    ∃ d, HeightLaw (sites A mirror g) (horizontal σ s t) (transverse σ s t)
      (target A mirror g) (u-u⁻¹) (-u⁻¹) d := by
  intro u
  apply affine_of_differences
  intro x hx y hy
  have hn : σ g.1 ≠ 0 := (map_ne_zero σ).mpr (by intro e; simp [e] at unit)
  have u0 : u ≠ 0 := div_ne_zero (right_ne_zero_of_mul nz)
    (mul_ne_zero (left_ne_zero_of_mul nz) hn)
  obtain ⟨a,b⟩ := reverse_coord σ s t (left_ne_zero_of_mul nz) unit
    (target_spec hx).2 (target_spec hy).2
  have e := congrArg (fun z => u⁻¹ * z) a
  rw [inv_mul_cancel_left₀ u0] at e
  unfold transverse
  linear_combination b - e

#print axioms direct_height
#print axioms reverse_height
end Erdos657.Geometry.Grid
