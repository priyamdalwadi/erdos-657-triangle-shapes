import GridStretch
import TubeChart
import TurnAffine

/-!
# The transverse bound in split coordinates

The two orientations share the same source and target edge. Near a
direct translation, a separated transverse pair forces the entire
reversing domain to have small horizontal diameter.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)}
  {σ : complexField K →+* ℂ} {s t : Vec}
  {g : Turn K} {x y z w : Plane K} {δ η M : ℝ}

theorem direct_horizontal (σ : complexField K →+* ℂ) (s t : Vec)
    (h : Hit g x z) (j : Hit g y w) :
    horizontal σ s t w - horizontal σ s t z =
      σ g.1 * (horizontal σ s t y - horizontal σ s t x) := by
  have e := congrArg σ (h.diff j)
  simp only [complexCode_sub,map_mul,map_sub] at e
  simp only [horizontal,add_sub_add_right_eq_sub,← mul_sub]
  rw [e]
  ring

def reverse_coef (σ : complexField K →+* ℂ) (s : Vec) (g : Turn K) :=
  s.2 / (s.1 * σ g.1)

theorem reverse_coord (σ : complexField K →+* ℂ) (s t : Vec)
    (nz : s.1 ≠ 0) (unit : ‖(g.1 : ℂ)‖ = 1)
    (h : Hit g (mirror x) z) (j : Hit g (mirror y) w) :
    reverse_coef σ s g * (horizontal σ s t w - horizontal σ s t z) =
        vertical σ s t y - vertical σ s t x ∧
    vertical σ s t w - vertical σ s t z =
        reverse_coef σ s g * (horizontal σ s t y - horizontal σ s t x) := by
  have gn : σ g.1 ≠ 0 := (map_ne_zero σ).mpr (by intro he; simp [he] at unit)
  have a := direct_horizontal σ s t h j
  have b := congrArg σ (turn_mirror unit j h)
  rw [← mirror_sub,mirror_involutive] at b
  simp only [mirror_sub,complexCode_sub,map_mul,map_sub] at b
  rw [a]
  simp only [horizontal,vertical,reverse_coef,add_sub_add_right_eq_sub,← mul_sub]
  constructor
  · field_simp
  rw [← b]
  field_simp

def Osc (P : Finset (Plane K)) (X Y : Plane K → ℂ) (δ : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ‖(Y y-Y x)-(X y-X x)‖ ≤ δ

def NearHeight (X Y : Plane K → ℂ) (ε : ℝ) (x y : Plane K) :=
  ‖(Y y-X y)-(Y x-X x)‖ ≤ ε

set_option maxHeartbeats 600000 in
theorem tube_stretch {p : Quad K}
    (nz : s.1 ≠ 0) (pos : 0 < δ) (eta : 0 < η)
    (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (hp : p ∈ cycles P P) (ne : p.1.1 ≠ p.1.2)
    (small : ‖σ (spin p).1-1‖ ≤ 1/4)
    (direct : ∀ u ∈ P, ∀ v ∈ P,
      ‖σ (spin p).1-1‖ * ‖horizontal σ s t v-horizontal σ s t u‖ ≤ M*δ)
    (gap : 4*δ ≤ ‖horizontal σ s t p.1.2 - horizontal σ s t p.1.1‖)
    (far : ¬ NearHeight (horizontal σ s t) (vertical σ s t) (η*δ) p.1.1 p.1.2) :
    ∀ u ∈ sites P mirror (revSpin p), ∀ v ∈ sites P mirror (revSpin p),
      ‖horizontal σ s t v-horizontal σ s t u‖ ≤
        ((10+M)/η)*‖horizontal σ s t p.1.2-horizontal σ s t p.1.1‖ := by
  intro u hu v hv
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1
  obtain ⟨h,j⟩ := revSpin_hits p ne
  have un := reverse_action.unit hp ne
  have same := (reverse_coord σ s t nz un h j).1
  obtain ⟨a,b⟩ := spin_hits p ne
  rw [direct_horizontal σ s t a b] at same
  obtain ⟨hu',z,hz,uz⟩ := mem_filter.mp hu
  obtain ⟨hv',w,hw,vw⟩ := mem_filter.mp hv
  obtain ⟨f,g⟩ := reverse_coord σ s t nz un uz vw
  refine reverse_stretch pos eta small same.symm gap (osc _ hx _ hy) ?_
    (direct _ hu' _ hv') f g (osc _ hu' _ hv') (osc _ hz _ hw)
  unfold NearHeight at far
  rw [show vertical σ s t p.1.2 - vertical σ s t p.1.1 -
    (horizontal σ s t p.1.2 - horizontal σ s t p.1.1) =
    (vertical σ s t p.1.2 - horizontal σ s t p.1.2) -
    (vertical σ s t p.1.1 - horizontal σ s t p.1.1) by ring]
  exact (lt_of_not_ge far).le

#print axioms tube_stretch
end Erdos657.Geometry.Grid
