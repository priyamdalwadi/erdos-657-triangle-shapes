import LayoutRounding

/-! # Exact projected cells and error estimates from rounding -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}
open Erdos657.Geometry.Tree Erdos657.Geometry.IslandForce
variable {U' V' W : Finset (Plane K)}
  {u v : ℂ} {i L k : ℕ} {Q A₀ G : ℝ} {l : ℕ → Plane K → Plane K × ℝ}
  {h q : ℕ → ℕ}
  {label : ℕ → Plane K → Bool × (Plane K × ℝ)} {R : ℕ → Plane K → ℝ}
  {c : Plane K → Plane K} {Z : Plane K → ℂ}

open Erdos657.Geometry.Grid

def cutoff (A₀ : ℝ) (R : ℕ → Plane K → ℝ) (i : ℕ) (x : Plane K) := A₀*R i x

variable (w : Rounding X Y W L B Q A₀ G R label c Z)
include w

theorem Rounding.iff_near (hi : i ≤ L+1) (hx : x ∈ W) (hy : y ∈ W) :
    ‖Z y-Z x‖ ≤ cutoff A₀ R i x ↔ label i y = label i x := by
  refine ⟨fun le => ?_,w.short hi hx hy⟩
  by_contra ne
  have ge := mul_le_mul_of_nonneg_right w.one (mul_pos w.posA (w.pos i hi x hx)).le
  rw [one_mul] at ge
  exact (w.long hi hx hy ne).not_ge (le.trans ge)

theorem Rounding.disks (i : ℕ) (hi : i ≤ L) (x) (hx : x ∈ W) :
    disk W Z (cutoff A₀ R i x) x = cell W (label i) (label i x) := by
  ext y
  simp only [disk,mem_filter,mem_cell]
  exact and_congr_right fun hy => w.iff_near (by omega) hx hy

theorem Rounding.term (x) (hx : x ∈ W) (y) (hy : y ∈ W) :
    Z y = Z x ↔ label (L+1) y = label (L+1) x := by
  refine ⟨fun eq => (w.iff_near le_rfl hx hy).mp ?_,w.anchor_eq x hx y hy⟩
  rw [eq,sub_self,norm_zero]
  exact (mul_pos w.posA (w.pos _ le_rfl x hx)).le

theorem Rounding.error (ha : 64*(1+‖u‖+‖v‖) ≤ A₀) (hx : x ∈ W) :
    16*envelope X Y (X ∘ c) (Y ∘ c) u v x ≤ cutoff A₀ R (L+1) x := by
  have h := w.width x hx
  have sum := add_le_add ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
  have le := mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 1+‖u‖+‖v‖)
  simp only [envelope,Function.comp_apply,cutoff]
  linarith only [le,mul_le_mul_of_nonneg_right ha (w.pos _ le_rfl _ hx).le]

theorem Rounding.resolution (ha : 64*(1+‖u‖+‖v‖) ≤ A₀) (hg : distortion J ≤ G)
    (x) (hx : x ∈ W) (y) (hy : y ∈ W) (ne : Z y ≠ Z x) :
    16*distortion J*envelope X Y (X ∘ c) (Y ∘ c) u v x ≤ ‖Z y-Z x‖ := by
  have l := w.long le_rfl hx hy (fun eq => ne (w.anchor_eq x hx y hy eq))
  rw [mul_comm (16:ℝ),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (w.error ha hx) (distortion_pos J).le).trans
    ((mul_le_mul_of_nonneg_right hg (mul_pos w.posA (w.pos _ le_rfl _ hx)).le).trans l.le)

#print axioms Rounding.resolution
end Erdos657.Geometry.Shells
