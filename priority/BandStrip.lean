import BandCharge
import AdaptiveSigns

/-!
# Reversal cannot preserve a narrow strip and a band on one side

Two well-separated matches in the strip control the affine part of
the reversing motion. The residual then has to change sign.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


theorem transfer_bound {x y z : ℂ} (hh : 0 < h) (hx : ‖b*x+u‖ ≤ 3*ε)
    (hy : ‖b*y+u‖ ≤ 3*ε) (far : h ≤ ‖y-x‖) (hb : ‖z-x‖ ≤ 2*B) :
    ‖b*z+u‖ ≤ (3+12*B/h)*ε := by
  have e := norm_sub_le (b*y+u) (b*x+u)
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul] at e
  have d : ‖b‖*h ≤ 6*ε := by
    linarith only [hx,hy,e,mul_le_mul_of_nonneg_left far (norm_nonneg b)]
  have bb : 0 ≤ B := by linarith only [hb,norm_nonneg (z-x)]
  have m : ‖b‖*(2*B) ≤ (12*B/h)*ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_right d bb]
  have f := norm_le_norm_sub_add (b*z+u) (b*x+u)
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul] at f
  linarith only [f,hx,(mul_le_mul_of_nonneg_left hb (norm_nonneg b)).trans m]

theorem change_sign {q v w : ℂ} (near : ‖q-1‖ ≤ 1/4)
    (side : ‖v‖ ≤ ‖w+v‖) :
    ‖v‖ ≤ 2*‖w-(-q⁻¹)*v‖ := by
  have h : 1/2 ≤ ‖q‖ := by
    have k := norm_sub_le q (q-1)
    rw [show q-(q-1) = 1 by ring,norm_one] at k
    linarith
  have pos : 0 < ‖q‖ := by linarith
  have step : ‖q⁻¹-1‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pos
    rw [← norm_mul,mul_sub,mul_inv_cancel₀ (norm_pos_iff.mp pos),mul_one,norm_sub_rev]
    linarith
  have e := norm_sub_le (w-(-q⁻¹)*v) ((q⁻¹-1)*v)
  rw [show w-(-q⁻¹)*v-(q⁻¹-1)*v = w+v by ring,norm_mul] at e
  linarith only [side,e,mul_le_mul_of_nonneg_right step (norm_nonneg v)]

theorem strip_match {q v w z : ℂ} (near : ‖q-1‖ ≤ 1/4) (hv : ‖v‖ ≤ ε) (hw : ‖w‖ ≤ ε)
    (eq : w = b*z+(-q⁻¹)*v+u) : ‖b*z+u‖ ≤ 3*ε := by
  have e := norm_sub_le w ((-q⁻¹)*v)
  rw [show w-(-q⁻¹)*v = b*z+u by rw [eq]; ring,norm_mul,norm_neg] at e
  linarith only [hw,e,mul_le_mul (inverse_bounds near).2 hv (norm_nonneg _) (by norm_num)]

#print axioms change_sign
end Erdos657.Geometry.Bands
