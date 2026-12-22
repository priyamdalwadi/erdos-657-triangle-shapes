import GridJoinedUniform
import AdaptiveLaw

/-!
# A band of comparable heights on a direct motion

If one of the two heights in a match dominates the other, it is
comparable to the norm of the affine part of the height update.
Where that affine part is small the whole source cell is narrow.
Elsewhere the heights on the same side are comparable.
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


def factor (B r : ℝ) := 4*((1+2*B/r)*3)

def relation (X Z : Plane K → ℂ) (B r : ℝ) (x y : Plane K) : Prop :=
  ‖X y-X x‖ ≤ 4*r ∨
    (‖Z y‖ ≤ factor B r * ‖Z x‖ ∧ ‖Z x‖ ≤ factor B r * ‖Z y‖)

theorem factor_le (hb : 0 < B) (hr : 0 < r) : 4 ≤ factor B r := by
  unfold factor
  linarith only [show 0 ≤ 2*B/r by positivity]

theorem affine_close (hr : 0 < r)
    (h : ¬ ‖b‖*r ≤ ‖b*X x+u‖) (k : ¬ ‖b‖*r ≤ ‖b*X y+u‖) :
    ‖X y-X x‖ ≤ 4*r := by
  have p : 0 < ‖b‖ := pos_of_mul_pos_left ((norm_nonneg _).trans_lt (lt_of_not_ge h)) hr.le
  have e := norm_sub_le (b*X y+u) (b*X x+u)
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul] at e
  apply le_of_mul_le_mul_left _ p
  linarith only [e,lt_of_not_ge h,lt_of_not_ge k,mul_pos p hr]

theorem affine_large (hr : 0 < r) (hx : ‖X x‖ ≤ B) (hy : ‖X y‖ ≤ B)
    (h : ‖b‖*r ≤ ‖b*X x+u‖) {m n : ℝ}
    (lo : n ≤ 4*‖b*X y+u‖) (hi : ‖b*X x+u‖ ≤ 3*m) : n ≤ factor B r*m := by
  have hb := (norm_nonneg _).trans hx
  have l : ‖b‖*(2*B) ≤ 2*B/r*‖b*X x+u‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*B))
  have e := norm_le_norm_sub_add (b*X y+u) (b*X x+u)
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul] at e
  have d : ‖X y-X x‖ ≤ 2*B := (norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq (two_mul _).symm)
  have m' : ‖b*X y+u‖ ≤ (1+2*B/r)*‖b*X x+u‖ := by
    linarith only [e,(mul_le_mul_of_nonneg_left d (norm_nonneg b)).trans l]
  unfold factor
  linarith only [lo,m'.trans (mul_le_mul_of_nonneg_left hi (by positivity))]

theorem dominant (h : Z (a x) = b*X x+c*Z x+u) (hc : 1/2 ≤ ‖c‖) (hd : ‖c‖ ≤ 2) :
    (4*‖Z (a x)‖ < ‖Z x‖ → ‖Z x‖ ≤ 4*‖b*X x+u‖ ∧ ‖b*X x+u‖ ≤ 3*‖Z x‖) ∧
    (4*‖Z x‖ < ‖Z (a x)‖ → ‖Z (a x)‖ ≤ 4*‖b*X x+u‖ ∧ ‖b*X x+u‖ ≤ 3*‖Z (a x)‖) := by
  have t := norm_sub_le (Z (a x)) (c*Z x)
  rw [show Z (a x)-c*Z x = b*X x+u by rw [h]; ring,norm_mul] at t
  have l := norm_sub_le (Z (a x)) (b*X x+u)
  rw [show Z (a x)-(b*X x+u) = c*Z x by rw [h]; ring,norm_mul] at l
  have e := norm_add_le (b*X x+u) (c*Z x)
  rw [show b*X x+u+c*Z x = Z (a x) by rw [h]; ring,norm_mul] at e
  constructor <;> intro hv <;> constructor <;>
    linarith only [hv,t,l,e,mul_le_mul_of_nonneg_right hc (norm_nonneg (Z x)),
      mul_le_mul_of_nonneg_right hd (norm_nonneg (Z x)),norm_nonneg (Z x),norm_nonneg (Z (a x))]

#print axioms affine_large
#print axioms dominant
end Erdos657.Geometry.Bands
