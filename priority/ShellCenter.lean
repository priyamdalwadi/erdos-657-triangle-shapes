import ShellPair
import ShellJoint

/-! # Changing the disk center while keeping the other island fixed -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


theorem gap_zero (X Y : Plane K → ℂ) (x : Plane K) : gap X Y x x = 0 := by
  simp [gap]

theorem gap_comm (X Y : Plane K → ℂ) (x y : Plane K) : gap X Y x y = gap X Y y x := by
  rw [gap,gap,norm_sub_rev (X x),norm_sub_rev (Y x)]

theorem gap_triangle (X Y : Plane K → ℂ) (x y z : Plane K) :
    gap X Y x z ≤ gap X Y x y + gap X Y y z := by
  exact max_le ((norm_sub_le_norm_sub_add_norm_sub _ (X y) _).trans
    (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((norm_sub_le_norm_sub_add_norm_sub _ (Y y) _).trans
    (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem gap_positive (σ : complexField K →+* ℂ) (hs : s.1 ≠ 0) (t : Vec)
    (ne : x ≠ y) : 0 < gap (horizontal σ s t) (vertical σ s t) x y := by
  apply lt_max_of_lt_left
  apply norm_pos_iff.mpr
  rw [horizontal,horizontal,add_sub_add_right_eq_sub,← mul_sub]
  exact mul_ne_zero hs (sub_ne_zero.mpr (σ.injective.ne (complexCode_injective.ne ne)))

theorem gap_in_box (h : Disk X Y U o a) (hx : x ∈ U) (hy : y ∈ U) :
    gap X Y x y ≤ 2*a := by
  refine (gap_triangle X Y x o y).trans ?_
  rw [gap_comm X Y o y,two_mul]
  exact add_le_add (max_le (h x hx).1 (h x hx).2) (max_le (h y hy).1 (h y hy).2)

theorem Window.recenter (w : Window C I n η P U V σ s t o e a b d)
    (hn : N ≤ n) (ht : 12*η ≤ τ) (hle : η ≤ 1/2) (hj : I ≤ J)
    (hx : x ∈ U) (hs : S ⊆ U) (hm : P.card ≤ J*S.card)
    (hr : 0 < r) (le : r ≤ 6*a)
    (box : Disk (horizontal σ s t) (vertical σ s t) S x r) :
    Window C J N τ P S V σ s t x e r b (d/2) := by
  have small := w.small
  have aux := mul_le_mul_of_nonneg_left hle w.sep.le
  have bound (Z : Plane K → ℂ) (h : d+a+b ≤ ‖Z e-Z o‖) (h' : ‖Z x-Z o‖ ≤ a) :
      d/2+r+b ≤ ‖Z e-Z x‖ := by
    linarith only [small,aux,w.rad,w.rad',le,h,h',norm_sub_le_norm_sub_add_norm_sub (Z e) (Z x) (Z o)]
  refine ⟨hn.trans w.large,w.proper,w.few,hs.trans w.left,w.right,w.apart.mono_left hs,
    hm,w.other.trans (Nat.mul_le_mul_right _ hj),w.fst,w.snd,hr,w.rad',half_pos w.sep,
    ?_,box,w.box',bound _ w.dx (w.box x hx).1,bound _ w.dy (w.box x hx).2⟩
  linarith only [small,le,w.rad',mul_le_mul_of_nonneg_left ht w.sep.le]

#print axioms Window.recenter
end Erdos657.Geometry.Shells
