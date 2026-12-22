import ShellNested
import IslandForceProjection

/-!
# Projecting a chord in a thin diagonal tube

The projection has coefficients determined by the center chord. Its
distance from a multiple of the sum of the coordinates is controlled
by the tube width times the individual displacement.
-/
noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Geometry.Residues Erdos657.Geometry.Tube Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o e x y : Plane K}
  {I C n : ℕ} {r d B η M : ℝ} {u v : ℂ}

theorem parallel_disks (hu : Disk X Y U o (12*r)) (hv : Disk X Y V e (12*r)) :
    parallel U V X Y (X e-X o) (Y e-Y o) (24*r) := by
  intro x hx y hy
  constructor
  · rw [show X y-X x-(X e-X o) = (X y-X e)-(X x-X o) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hv y hy).1 (hu x hx).1).trans_eq (by ring))
  · rw [show Y y-Y x-(Y e-Y o) = (Y y-Y e)-(Y x-Y o) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hv y hy).2 (hu x hx).2).trans_eq (by ring))

theorem chord_near (thin : Tube.Tube P X Y 1 0 r) (hx : x ∈ P) (hy : y ∈ P) :
    ‖(Y y-Y x)-(X y-X x)‖ ≤ 2*r := by
  rw [show (Y y-Y x)-(X y-X x) = (Y y-1*X y-0)-(Y x-1*X x-0) by ring,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (thin _ hy) (thin _ hx))

theorem span_across (hm : 2 ≤ M) (near : ‖(Y y-Y x)-(X y-X x)‖ ≤ 2*r)
    (large : 3*r ≤ ‖X y-X x‖) :
    span X Y x y ≤ M*‖X y+Y y-(X x+Y x)‖ := by
  let a := X y-X x
  let b := Y y-Y x
  have upper : ‖b‖ ≤ 2*r + ‖a‖ := by
    calc
      ‖b‖ = ‖(b-a)+a‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left near _)
  have lower : 2*‖a‖ ≤ ‖a+b‖ + 2*r := by
    calc
      2*‖a‖ = ‖(2:ℂ)*a‖ := by simp
      _ = ‖(a+b)-(b-a)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right near _)
  rw [show X y+Y y-(X x+Y x) = a+b by unfold a b; ring]
  change ‖a‖ + ‖b‖ ≤ _
  change 3*r ≤ ‖a‖ at large
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem projection_lower (hd : 0 < d) (hm : 2 ≤ M) (small : 4*M*r ≤ d)
    (large : d ≤ ‖u‖) (near : ‖v-u‖ ≤ 2*r)
    (sum : span X Y x y ≤ M*‖X y+Y y-(X x+Y x)‖) :
    span X Y x y ≤ (2*M/d)*‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ := by
  have hr : 0 ≤ 2*r := (norm_nonneg _).trans near
  have hs : 0 ≤ span X Y x y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have error : ‖(u-v)*(X y-X x)‖ ≤ 2*r*span X Y x y := by
    rw [norm_mul,norm_sub_rev u]
    exact mul_le_mul near (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hr
  have control :
      ‖u‖*‖X y+Y y-(X x+Y x)‖ ≤ ‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ + 2*r*span X Y x y := by
    rw [← norm_mul,show u*(X y+Y y-(X x+Y x)) =
      IslandForce.proj X Y u v y - IslandForce.proj X Y u v x + (u-v)*(X y-X x) by unfold IslandForce.proj; ring]
    exact (norm_add_le _ _).trans (add_le_add_right error _)
  have step := (mul_le_mul_of_nonneg_right large hs).trans
    (mul_le_mul_of_nonneg_left sum (norm_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [step,mul_le_mul_of_nonneg_left control (show 0 ≤ M by linarith),
    mul_le_mul_of_nonneg_right small hs]

theorem projection_upper (hu : ‖u‖ ≤ 3*B) (hv : ‖v‖ ≤ 3*B)
    (X Y : Plane K → ℂ) (x y : Plane K) :
    ‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ ≤ 6*B*gap X Y x y := by
  have hb : 0 ≤ 3*B := (norm_nonneg _).trans hu
  rw [show IslandForce.proj X Y u v y - IslandForce.proj X Y u v x = v*(X y-X x) + u*(Y y-Y x) by
    unfold IslandForce.proj; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_sub_rev (X y),norm_sub_rev (Y y)]
  exact (add_le_add (mul_le_mul hv (le_max_left _ _) (norm_nonneg _) hb)
    (mul_le_mul hu (le_max_right _ _) (norm_nonneg _) hb)).trans_eq (by unfold gap; ring)

#print axioms projection_lower
#print axioms projection_upper
end Erdos657.Geometry.Shells
