import LayoutVisible

/-!
# A gap ratio sufficient for exact decoding with the visible projection
-/
noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Geometry.Residues Erdos657.Geometry.Tube Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o e x y : Plane K}
  {I C n : ℕ} {r d B η M : ℝ} {u v : ℂ}

theorem span_vs_gap (X Y : Plane K → ℂ) (x y : Plane K) :
    gap X Y x y ≤ span X Y x y ∧ span X Y x y ≤ 2 * gap X Y x y := by
  rw [span,gap,norm_sub_rev (X y),norm_sub_rev (Y y),two_mul]
  exact ⟨max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)),
    add_le_add (le_max_left _ _) (le_max_right _ _)⟩

theorem visible_of_ratio {α : Type} {q : Plane K → α} {L A δ θ : ℝ}
    (hl : 0 < L) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (small : L*(A*θ+2*δ*(1+θ)) < 1)
    (bound : ∀ x ∈ U ∪ V, ∀ y ∈ U ∪ V,
      span X Y x y ≤ L*‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ ∧
      ‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ ≤ A*gap X Y x y)
    (ratio : ∀ x ∈ U, ∀ z ∈ U, q x ≠ q z → ∀ y ∈ V, ∀ w ∈ V, q y = q w →
      0 < gap X Y x z ∧ gap X Y y w ≤ θ*gap X Y x z) :
    Visible U V q X Y u v δ := by
  intro x hx z hz neq y hy w hw eq
  obtain ⟨pos,sep⟩ := ratio x hx z hz neq y hy w hw eq
  have lower := (span_vs_gap X Y x z).1.trans
    (bound _ (mem_union_left _ hx) _ (mem_union_left _ hz)).1
  have upper := (bound _ (mem_union_right _ hy) _ (mem_union_right _ hw)).2
  have err := mul_le_mul_of_nonneg_left (add_le_add (span_vs_gap X Y x z).2
    ((span_vs_gap X Y y w).2.trans (mul_le_mul_of_nonneg_left sep (by norm_num)))) hd
  have est := add_le_add (upper.trans (mul_le_mul_of_nonneg_left sep ha)) err
  refine lt_of_le_of_lt est ((mul_lt_mul_iff_right₀ hl).mp ?_)
  refine lt_of_lt_of_le ?_ lower
  convert mul_lt_mul_of_pos_right small pos using 1 <;> ring

#print axioms visible_of_ratio
end Erdos657.Geometry.Shells
