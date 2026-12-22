import TubePairs

/-!
# Uniformly thin affine tubes determine squared displacements
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


variable {Y : Plane K → ℂ} {B δ : ℝ} {a b : ℂ}

def Tube (P : Finset (Plane K)) (X Y : Plane K → ℂ) (a b : ℂ) (δ : ℝ) :=
  ∀ x ∈ P, ‖Y x - a * X x - b‖ ≤ δ

theorem edge (box : ∀ i ∈ P, ‖X i‖ ≤ B) (thin : Tube P X Y a b δ)
    {x y} (hx : x ∈ P) (hy : y ∈ P) :
    ‖(X x-X y)*(Y x-Y y) - a * (X x-X y)^2‖ ≤ 4*B*δ := by
  have dx : ‖X x-X y‖ ≤ B+B := (norm_sub_le _ _).trans (add_le_add (box _ hx) (box _ hy))
  have dy := (norm_sub_le _ _).trans (add_le_add (thin _ hx) (thin _ hy))
  rw [show (X x-X y)*(Y x-Y y) - a * (X x-X y)^2 =
      (X x-X y)*((Y x-a*X x-b) - (Y y-a*X y-b)) by ring,norm_mul]
  exact (mul_le_mul dx dy (norm_nonneg _) ((norm_nonneg _).trans dx)).trans_eq (by ring)

theorem approx_square (box : ∀ i ∈ P, ‖X i‖ ≤ B) (thin : Tube P X Y a b δ)
    (prod : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P,
      len (x,y) = len (z,w) → (X x-X y)*(Y x-Y y) = (X z-X w)*(Y z-Y w))
    (ha : 0 < ‖a‖) (cost : 8*B*δ ≤ ‖a‖ * r^2) : ApproxSquare P X r := by
  intro x hx y hy z hz w hw e
  have u := edge box thin hx hy
  have v := edge box thin hz hw
  rw [prod _ hx _ hy _ hz _ hw e] at u
  have eq := (norm_sub_le _ _).trans (add_le_add v u)
  rw [sub_sub_sub_cancel_left,← mul_sub,norm_mul] at eq
  exact (mul_le_mul_iff_right₀ ha).mp (eq.trans (by linarith))

#print axioms approx_square
end Erdos657.Geometry.Tube
