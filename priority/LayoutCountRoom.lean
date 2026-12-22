import LayoutCount

/-!
# Population parameters supplied by simultaneous nested partitions
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V W W₁ W₂ : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L M k i J : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r s : ℕ → Plane K → Plane K × ℝ} {x y : Plane K}
  {Z : Plane K → ℂ} {E : Plane K → ℝ} {R : ℕ → Plane K → ℝ} {ε η : ℝ}

theorem level_fits_room (q : ℕ → ℕ) (hi : i < M) : q i < room q M := by
  have e : room q M = (q i+1) * ∏ j ∈ (range M).erase i, (q j+1) := by
    exact (mul_prod_erase (range M) (fun j => q j+1) (mem_range.mpr hi)).symm
  rw [e]
  exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _
    (prod_pos fun _ _ => Nat.succ_pos _))

theorem layout_room (q : ℕ → ℕ) (len : L+1 < M) (hk : 2 ≤ k)
    (hη : 1 ≤ η*k) :
    2*q (L+1) ≤ 2*room q M ∧
    0 < 100*k*(M+1)*room q (L+1) ∧
    6*(q L : ℝ) ≤ η*((100*k*(M+1)*room q (L+1):ℕ):ℝ) := by
  have hr := level_fits_room q (Nat.lt_succ_self L)
  have pos : 0 < room q (L+1) := Nat.zero_lt_of_lt hr
  have kp : 0 < k := by omega
  refine ⟨Nat.mul_le_mul_left _ (level_fits_room q len).le,by positivity,?_⟩
  have lr : (q L:ℝ) ≤ room q (L+1) := by exact_mod_cast hr.le
  have a := mul_le_mul_of_nonneg_left hη
    (by positivity : 0 ≤ 100*((M:ℝ)+1)*room q (L+1))
  push_cast
  linarith only [a,lr,Nat.cast_nonneg (α := ℝ) (room q (L+1)),
    show (0:ℝ) ≤ M*room q (L+1) by positivity]

#print axioms layout_room
end Erdos657.Geometry.Shells
